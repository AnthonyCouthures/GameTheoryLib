import Lean.AutoDecl
import Lean.Data.Json
import Lean.DeclarationRange
import Lean.DocString
import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Meta.Instances
import Lean.PrettyPrinter
import Lean.Util.CollectAxioms

/-!
# Portable Lean 4 Paper Inspector

Extracts public declarations, pretty-printed Lean type signatures (including structure
fields and definition bodies), local and foundation-library dependency edges, docstrings,
source line numbers, Lean version, library module mappings, and exact axiom lists from a
compiled Lean 4 module.

Run from any repository that depends on `GameTheoryLib`:
```sh
lake env lean --run .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \
  <RootModule> [NamespacePrefix] [OutFile] [--lib Prefix1,Prefix2]
```

Options:
- `--lib <Prefix>` (repeatable or comma-separated): external Lean namespace prefix(es)
  to track as foundation library dependencies (defaults to `GameTheoryLib`).

Output: a single `PAPER_INSPECT <json>` line on stdout (or written to `OutFile`).
-/

open Lean

private def standardAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def hasPrefix (pfx n : Name) : Bool :=
  pfx.isAnonymous || pfx.isPrefixOf n

private structure CliConfig where
  modStr : String := ""
  prefixStr? : Option String := none
  outFile? : Option String := none
  libPrefixes : Array Name := #[]

private def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

private def parseLibList (raw : String) : Array Name :=
  (raw.splitOn ",").foldl (init := #[]) fun acc part =>
    let trimmed := trimStr part
    if trimmed.isEmpty then acc else acc.push trimmed.toName

private def stripLibEq? (arg : String) : Option String :=
  match arg.toList with
  | '-' :: '-' :: 'l' :: 'i' :: 'b' :: '=' :: rest => some (String.ofList rest)
  | _ => none

private def parseArgs (args : List String) : Except String CliConfig := do
  let rec loop (rest : List String) (pos : Array String) (libs : Array Name) :
      Except String (Array String × Array Name) := do
    match rest with
    | [] => pure (pos, libs)
    | "--lib" :: val :: tail =>
        loop tail pos (libs ++ parseLibList val)
    | "--lib" :: [] =>
        throw "Missing value after --lib"
    | arg :: tail =>
        if let some val := stripLibEq? arg then
          loop tail pos (libs ++ parseLibList val)
        else if arg.startsWith "--" then
          throw s!"Unknown flag: {arg}"
        else
          loop tail (pos.push arg) libs
  let (pos, libs) ← loop args #[] #[]
  let some modStr := pos[0]? | throw "Missing <RootModule>"
  pure {
    modStr
    prefixStr? := pos[1]?
    outFile? := pos[2]?
    libPrefixes := if libs.isEmpty then #[`GameTheoryLib] else libs
  }

/-- Pretty-print a declaration's full statement (signature, structure fields, or def body),
with parent namespaces opened for readability, falling back to `Meta.ppExpr info.type`. -/
private def formatStatement (name : Name) (info : ConstantInfo) : MetaM String := do
  let rec parents : Name → List Name
    | .str p _ => if p.isAnonymous then [] else p :: parents p
    | _ => []
  let opened := parents name ++ [`GameTheoryLib, `GameTheoryLib.TwoPlayerGame,
    `GameTheoryLib.MathlibExtras, `MeasureTheory]
  try
    withTheReader Core.Context
        (fun c => { c with openDecls := opened.eraseDups.map (OpenDecl.simple · []) }) do
      let signature := (← PrettyPrinter.ppSignature name).fmt.pretty 90
      let env ← getEnv
      if isStructure env name then
        let ctor := getStructureCtor env name
        Meta.forallTelescope ctor.type fun xs _ => do
          let mut text := signature ++ " where"
          for x in xs[ctor.numParams:] do
            let field ← x.fvarId!.getDecl
            let type := ((← Meta.ppExpr field.type).nest 6).pretty 84
            text := text ++ s!"\n  {field.userName.eraseMacroScopes} : {type}"
          return text
      else if let .defnInfo val := info then
        let rec countSigBinders (seen : NameSet) : Expr → Nat
          | .forallE nm _ b bi =>
              if bi.isInstImplicit && nm.hasMacroScopes then
                1 + countSigBinders seen b
              else if b.hasLooseBVar 0 || (!nm.hasMacroScopes && !seen.contains nm) then
                1 + countSigBinders (seen.insert nm) b
              else 0
          | _ => 0
        Meta.forallBoundedTelescope val.type (some (countSigBinders {} val.type)) fun xs _ => do
          return signature ++ " :=\n  " ++ ((← Meta.ppExpr (val.value.beta xs)).nest 2).pretty 88
      else
        return signature
  catch _ =>
    try
      let tyFmt ← Meta.ppExpr info.type
      let tyStr := tyFmt.pretty 88
      let params := match info.levelParams with
        | [] => ""
        | ps => ".{" ++ String.intercalate ", " (ps.map Name.toString) ++ "}"
      return s!"{name}{params} : {tyStr}"
    catch _ =>
      return ""

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error err =>
        IO.eprintln s!"Error: {err}"
        IO.eprintln "Usage: lake env lean --run InspectPaper.lean <RootModule> [NamespacePrefix] [OutFile] [--lib Prefix1,Prefix2]"
        return 1
  let modStr := cfg.modStr
  let prefixStr := cfg.prefixStr?.getD modStr
  let modName := modStr.toName
  let pfxName := prefixStr.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := modName }] {} (loadExts := true)
  let coreCtx : Core.Context := { fileName := "<inspect>", fileMap := default }
  let coreState : Core.State := { env }
  let (json, _) ← (Meta.MetaM.run' do
    let env ← getEnv
    let mut localIds : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if !hasPrefix pfxName mod && mod != modName then continue
      for name in data.constNames do
        if ← isAutoDeclOrPrivate_Internal name then continue
        if !hasPrefix pfxName name then continue
        localIds := localIds.insert name

    let mut decls : Array Json := #[]
    let mut allUnexpected : Array String := #[]
    let mut libModules : Array (String × Json) := #[]
    let mut seenLibMods : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if !hasPrefix pfxName mod && mod != modName then continue
      for name in data.constNames do
        if ← isAutoDeclOrPrivate_Internal name then continue
        if !hasPrefix pfxName name then continue
        let some info := env.find? name | continue
        let line := match (← findDeclarationRanges? name) with
          | some loc => loc.selectionRange.pos.line
          | none => 0
        let kind ← match info with
          | .thmInfo _ => pure (if ← Meta.isInstance name then "Instance" else "Theorem")
          | .inductInfo _ => pure "Type"
          | .defnInfo _ => pure (if ← Meta.isInstance name then "Instance" else "Definition")
          | .opaqueInfo _ => pure "Opaque"
          | .axiomInfo _ => pure "Axiom"
          | _ => continue
        let mut usesLocal : Array String := #[]
        let mut usesLibrary : Array String := #[]
        for dep in info.getUsedConstantsAsSet.toList do
          if dep == name then continue
          if localIds.contains dep then
            usesLocal := usesLocal.push dep.toString
          else if !hasPrefix pfxName dep && cfg.libPrefixes.any (fun lp => lp.isPrefixOf dep) then
            usesLibrary := usesLibrary.push dep.toString
            if !seenLibMods.contains dep then
              seenLibMods := seenLibMods.insert dep
              if let some idx := env.getModuleIdxFor? dep then
                if let some modName := env.header.moduleNames[idx.toNat]? then
                  libModules := libModules.push (dep.toString, toJson modName.toString)
        let doc := (← findDocString? env name).getD ""
        let statement ← formatStatement name info
        let axioms ← collectAxioms name
        let unexpected := axioms.filter fun a => !standardAxioms.contains a
        for u in unexpected do
          allUnexpected := allUnexpected.push s!"{name}: {u}"
        decls := decls.push <| Json.mkObj [
          ("id", toJson name.toString),
          ("module", toJson mod.toString),
          ("kind", toJson kind),
          ("line", toJson line),
          ("doc", toJson doc),
          ("statement", toJson statement),
          ("usesLocal", toJson (usesLocal.qsort (· < ·))),
          ("usesLibrary", toJson (usesLibrary.qsort (· < ·))),
          ("axioms", toJson ((axioms.map Name.toString).qsort (· < ·))),
          ("unexpectedAxioms", toJson ((unexpected.map Name.toString).qsort (· < ·)))
        ]
    let out := Json.mkObj [
      ("leanVersion", toJson Lean.versionString),
      ("module", toJson modStr),
      ("prefix", toJson prefixStr),
      ("libraryPrefixes", toJson (cfg.libPrefixes.map Name.toString)),
      ("libraryModules", Json.mkObj libModules.toList),
      ("declarationCount", toJson decls.size),
      ("unexpectedAxioms", toJson allUnexpected),
      ("declarations", .arr decls)
    ]
    return out
  ).toIO coreCtx coreState
  let payload := "PAPER_INSPECT " ++ json.compress ++ "\n"
  match cfg.outFile? with
  | some path => IO.FS.writeFile (System.FilePath.mk path) payload
  | none => IO.print payload
  return 0
