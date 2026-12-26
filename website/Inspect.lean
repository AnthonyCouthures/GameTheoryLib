import Lean.AutoDecl
import Lean.Data.Json
import Lean.DeclarationRange
import Lean.DocString
import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Meta.Instances
import Lean.Util.CollectAxioms
import GameTheoryLib
import GameTheoryLib.Examples
import GameTheoryLib.Papers

/-! Inspect the package from outside its import graph. Run via `node website/build.mjs --refresh`. -/
open Lean

private def inspectPackage : MetaM Unit := do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    let mut items := #[]
    for name in data.constNames do
      if ← isAutoDeclOrPrivate_Internal name then continue
      let some info := env.find? name | continue
      let some loc ← findDeclarationRanges? name | continue
      let kind ← match info with
        -- Proposition-valued instances such as `Finite` are stored as theorems.
        | .thmInfo _ => pure (if ← Meta.isInstance name then "Instance" else "Theorem")
        | .inductInfo _ => pure "Type"
        | .defnInfo _ => pure (if ← Meta.isInstance name then "Instance" else "Definition")
        | .opaqueInfo _ => pure "Opaque"
        | .axiomInfo _ => pure "Axiom"
        | _ => continue
      let mut localRefs : Array String := #[]
      for n in info.getUsedConstantsAsSet.toList do
        if (`GameTheoryLib).isPrefixOf n then
          localRefs := localRefs.push n.toString
      let doc ← findDocString? env name
      items := items.push <| Json.mkObj [
        ("id", toJson name.toString), ("kind", toJson kind),
        ("line", toJson loc.selectionRange.pos.line),
        ("doc", toJson (doc.getD "")),
        ("uses", toJson localRefs),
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
