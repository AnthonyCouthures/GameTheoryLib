import Lean
import Lean4Games
import Lean4Games.Examples

/-! Inspect the package from outside its import graph. Run via `node website/build.mjs --refresh`. -/
open Lean

private def inspectPackage : MetaM Unit := do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lean4Games).isPrefixOf mod do continue
    let mut items := #[]
    for name in data.constNames do
      if ← isAutoDeclOrPrivate_Internal name then continue
      let some info := env.find? name | continue
      let some loc ← findDeclarationRanges? name | continue
      let kind ← match info with
        | .thmInfo _ => pure "Theorem"
        | .inductInfo _ => pure "Type"
        | .defnInfo _ => pure (if ← Meta.isInstance name then "Instance" else "Definition")
        | .opaqueInfo _ => pure "Opaque"
        | .axiomInfo _ => pure "Axiom"
        | _ => continue
      let refs := info.getUsedConstantsAsSet.toList.filter fun n =>
        (`Lean4Games).isPrefixOf n || n == `Finset.exists_max_image ||
        [`Function.update, `Function.update_self, `Function.update_of_ne,
          `Function.update_eq_self].contains n
      items := items.push <| Json.mkObj [
        ("id", toJson name.toString), ("kind", toJson kind),
        ("line", toJson loc.selectionRange.pos.line), ("end", toJson loc.range.endPos.line),
        ("type", toJson (← Meta.ppExpr info.type).pretty),
        ("uses", toJson (refs.map Name.toString)),
        ("axioms", toJson ((← collectAxioms name).map Name.toString))]
    let imports := data.imports.map fun i => i.module.toString
    let result := Json.mkObj [("name", toJson mod.toString),
      ("imports", toJson imports), ("items", .arr items)]
    IO.println ("MODULE " ++ result.compress)

#eval inspectPackage

open Lean4Games.Examples in
#eval IO.println ("PAYOFFS " ++ (toJson
  ([Row.top, .bottom, .exit].map fun r => [Column.left, .right].map (payoffs r))).compress)
