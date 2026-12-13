import Lean.AutoDecl
import Lean.Data.Json
import Lean.DeclarationRange
import Lean.DocString
import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Meta.Instances
import Lean.Util.CollectAxioms
import Lean4Games
import Lean4Games.Examples

/-! Inspect the package from outside its import graph. Run via `node website/build.mjs --refresh`. -/
open Lean

private def inspectPackage : MetaM Unit := do
  let env ← getEnv
  let mut extKeepCache : Std.HashMap Name (Option String) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lean4Games).isPrefixOf mod do continue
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
      let mut externalRefs : Array (String × String) := #[]
      for n in info.getUsedConstantsAsSet.toList do
        if (`Lean4Games).isPrefixOf n then
          localRefs := localRefs.push n.toString
        else if let some cached := extKeepCache[n]? then
          if let some srcMod := cached then
            externalRefs := externalRefs.push (n.toString, srcMod)
        else
          let mut keepMod : Option String := none
          if let some idx := env.getModuleIdxFor? n then
            let srcMod := env.header.moduleNames[idx]!
            if (`Mathlib).isPrefixOf srcMod then
              unless ← isAutoDeclOrPrivate_Internal n do
                if let some extInfo := env.find? n then
                  let keep ← match extInfo with
                    | .thmInfo _ => pure true
                    | .inductInfo _ => pure true
                    | .defnInfo _ => pure !(← Meta.isInstance n)
                    | _ => pure false
                  if keep then
                    keepMod := some srcMod.toString
          extKeepCache := extKeepCache.insert n keepMod
          if let some srcMod := keepMod then
            externalRefs := externalRefs.push (n.toString, srcMod)
      let doc ← findDocString? env name
      let extJson := externalRefs.map fun (n, m) => Json.arr #[toJson n, toJson m]
      items := items.push <| Json.mkObj [
        ("id", toJson name.toString), ("kind", toJson kind),
        ("line", toJson loc.selectionRange.pos.line), ("end", toJson loc.range.endPos.line),
        ("type", toJson (← Meta.ppExpr info.type).pretty),
        ("doc", toJson (doc.getD "")),
        ("uses", toJson localRefs),
        ("external", .arr extJson),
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

open Lean4Games.Examples.MatchingPenniesExit in
#eval IO.println ("PAYOFFS " ++ (toJson
  ([Row.top, .bottom, .exit].map fun r => [Column.left, .right].map (payoffs r))).compress)
