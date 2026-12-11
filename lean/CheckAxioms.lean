import Lean
import WilyCoyote
/-!
Run with `lake env lean CheckAxioms.lean` after `lake build`.
Fails if any theorem in the `WilyCoyote` namespace depends on an axiom other than
Lean's three standard ones. This catches `sorry` (sorryAx), `native_decide`
(Lean.ofReduceBool) and any `axiom` someone adds.
-/
open Lean in
#eval show Lean.Core.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut n := 0
  for (name, info) in env.constants.toList do
    if (`WilyCoyote).isPrefixOf name && !name.isInternal then
      if let .thmInfo _ := info then
        n := n + 1
        let axs ← collectAxioms name
        for a in axs do
          if !allowed.contains a then bad := bad.push s!"{name} uses {a}"
  if bad.isEmpty then
    IO.println s!"axiom check passed: {n} theorems use only standard axioms"
  else
    throwError "axiom check FAILED:\n{"\n".intercalate bad.toList}"
