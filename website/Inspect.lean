import Lean.AutoDecl
import Lean.Data.Json
import Lean.DeclarationRange
import Lean.DocString
import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Meta.Instances
import Lean.PrettyPrinter
import Lean.Util.CollectAxioms
import GameTheoryLib
import GameTheoryLib.Examples
import GameTheoryLib.Papers

/-! Inspect the package from outside its import graph. Run via `node website/build.mjs --refresh`. -/
open Lean

/-- The kind shown in the catalog, or `none` for a declaration that the catalog skips. -/
private def catalogKind? (name : Name) (info : ConstantInfo) : MetaM (Option String) := do
  if ← isAutoDeclOrPrivate_Internal name then return none
  if (← findDeclarationRanges? name).isNone then return none
  match info with
    -- Proposition-valued instances such as `Finite` are stored as theorems.
    | .thmInfo _ => return some (if ← Meta.isInstance name then "Instance" else "Theorem")
    | .inductInfo _ => return some "Type"
    | .defnInfo _ => return some (if ← Meta.isInstance name then "Instance" else "Definition")
    | .opaqueInfo _ => return some "Opaque"
    | .axiomInfo _ => return some "Axiom"
    | _ => return none

/-- The constants in the statement of a declaration. This is the type of a theorem, the type and
body of a definition, and for a structure or inductive type also the types of its constructors,
which hold the fields. -/
private def statementConstants (env : Environment) (info : ConstantInfo) : NameSet :=
  match info with
  | .thmInfo val => val.type.getUsedConstantsAsSet
  | .inductInfo val => val.ctors.foldl (init := val.type.getUsedConstantsAsSet) fun s c =>
      match env.find? c with
      | some ctor => s ++ ctor.type.getUsedConstantsAsSet
      | none => s
  | _ => info.getUsedConstantsAsSet

/-- Follow `start` through the package declarations that the catalog skips, such as private lemmas,
constructors and generated matchers, up to the declarations that it lists. With `statement`, do not
look inside skipped theorems, since a proof within a statement is not part of what it says. -/
private partial def resolveSkipped (env : Environment) (kinds : NameMap String)
    (package : NameSet) (statement : Bool) (start : NameSet) : NameSet :=
  let rec go (todo : List Name) (seen found : NameSet) : NameSet :=
    match todo with
    | [] => found
    | n :: todo =>
      if seen.contains n || !package.contains n then go todo seen found else
      let seen := seen.insert n
      if kinds.contains n then go todo seen (found.insert n) else
      match env.find? n with
      | none => go todo seen found
      | some info =>
        if statement && info.isTheorem then go todo seen found else
        go (info.getUsedConstantsAsSet.toList ++ todo) seen found
  go start.toList {} {}

/-- The Lean names of the results listed in the `paper.json` of both bundled paper reports. -/
private def reportedResults : IO NameSet := do
  let mut names : NameSet := {}
  for paper in ["sample", "cmop11"] do
    let text ← IO.FS.readFile s!"scripts/paper-report/{paper}/paper.json"
    let results ← IO.ofExcept do (← (← Json.parse text).getObjVal? "results").getArr?
    for result in results do
      if let .ok name := result.getObjValAs? String "leanDecl" then names := names.insert name.toName
  return names

/-- The complete statement of a declaration as Lean prints it, with every hypothesis that the source
declares earlier in a section. A definition also shows its body, and a structure its fields. Names
are shortened as if the usual namespaces were open. -/
private def printStatement (name : Name) (info : ConstantInfo) : MetaM String := do
  let rec parents : Name → List Name
    | .str p _ => if p.isAnonymous then [] else p :: parents p
    | _ => []
  let opened := parents name ++ [`GameTheoryLib.PayoffSpace, `GameTheoryLib.TwoPlayerGame,
    `GameTheoryLib.MathlibExtras, `Convexity, `MeasureTheory, `Module]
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
    else return signature

private def inspectPackage : MetaM Unit := do
  let env ← getEnv
  let reported ← reportedResults
  let mut kinds : NameMap String := {}
  let mut package : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    for name in data.constNames do
      package := package.insert name
      let some info := env.find? name | continue
      if let some kind ← catalogKind? name info then kinds := kinds.insert name kind
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    let mut items := #[]
    for name in data.constNames do
      let some kind := kinds.find? name | continue
      let some info := env.find? name | continue
      let some loc ← findDeclarationRanges? name | continue
      let mut localRefs : Array String := #[]
      for n in info.getUsedConstantsAsSet.toList do
        if (`GameTheoryLib).isPrefixOf n then
          localRefs := localRefs.push n.toString
      let resolve (statement : Bool) (constants : NameSet) : Array String :=
        (resolveSkipped env kinds package statement constants).toArray.map Name.toString
      let doc ← findDocString? env name
      let mut statement : List (String × Json) := []
      if reported.contains name then
        statement := [("statement", toJson (← printStatement name info))]
      items := items.push <| Json.mkObj <| statement ++ [
        ("id", toJson name.toString), ("kind", toJson kind),
        ("line", toJson loc.selectionRange.pos.line),
        ("doc", toJson (doc.getD "")),
        ("uses", toJson localRefs),
        ("resolvedUses", toJson (resolve false info.getUsedConstantsAsSet)),
        ("statementUses", toJson (resolve true (statementConstants env info))),
        ("axioms", toJson ((← collectAxioms name).map Name.toString))]
    let imports := data.imports.map fun i => i.module.toString
    let modDoc := match getModuleDoc? env mod with
      | some docs => String.intercalate "\n\n" (docs.toList.map ModuleDoc.doc)
      | none => ""
    let result := Json.mkObj [("name", toJson mod.toString),
      ("doc", toJson modDoc),
      ("imports", toJson imports), ("items", .arr items)]
    IO.println ("MODULE " ++ result.compress)

#eval inspectPackage

open GameTheoryLib.Examples.MatchingPenniesExit in
#eval IO.println ("PAYOFFS " ++ (toJson
  ([Row.top, .bottom, .exit].map fun r => [Column.left, .right].map (payoffs r))).compress)
