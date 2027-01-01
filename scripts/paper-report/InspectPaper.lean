import Lean.AutoDecl
import Lean.Data.Json
import Lean.DeclarationRange
import Lean.DocString
import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Meta.Instances
import Lean.Util.CollectAxioms

/-!
# Portable Lean 4 Paper Inspector

Extracts public declarations, local and `GameTheoryLib` dependency edges, docstrings,
source line numbers, and axiom lists from a compiled Lean module.

Run from any repository that depends on `GameTheoryLib`:
```sh
lake env lean --run .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \
  <RootModule> [NamespacePrefix] [OutFile]
```

Output: a single `PAPER_INSPECT <json>` line on stdout.
-/

open Lean

private def standardAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def hasPrefix (pfx n : Name) : Bool :=
  pfx.isAnonymous || pfx.isPrefixOf n

unsafe def main (args : List String) : IO UInt32 := do
  let some modStr := args[0]? | do
    IO.eprintln "Usage: lake env lean --run InspectPaper.lean <ModuleName> [NamespacePrefix] [OutFile]"
    return 1
  let prefixStr := args[1]?.getD modStr
  let outFile? : Option String := args[2]?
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
          else if (`GameTheoryLib).isPrefixOf dep && !hasPrefix pfxName dep then
            usesLibrary := usesLibrary.push dep.toString
        let doc := (← findDocString? env name).getD ""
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
          ("usesLocal", toJson (usesLocal.qsort (· < ·))),
          ("usesLibrary", toJson (usesLibrary.qsort (· < ·))),
          ("axioms", toJson ((axioms.map Name.toString).qsort (· < ·))),
          ("unexpectedAxioms", toJson ((unexpected.map Name.toString).qsort (· < ·)))
        ]
    let out := Json.mkObj [
      ("module", toJson modStr),
      ("prefix", toJson prefixStr),
      ("declarationCount", toJson decls.size),
      ("unexpectedAxioms", toJson allUnexpected),
      ("declarations", .arr decls)
    ]
    return out
  ).toIO coreCtx coreState
  let payload := "PAPER_INSPECT " ++ json.compress ++ "\n"
  match outFile? with
  | some path => IO.FS.writeFile (System.FilePath.mk path) payload
  | none => IO.print payload
  return 0
