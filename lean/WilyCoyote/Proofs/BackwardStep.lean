import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates

/-! Generic lifting of a step-local backward-closed predicate to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem backward_step {s0 : Config × Int} {P : Config → Prop}
    (hclosed : ∀ d c p q, stepP (d, q) = some (c, p) → P c → P d)
    (k : Nat) (c : Config) (p : Int) (hk : 1 ≤ k)
    (h : runP k s0 = some (c, p)) (hc : P c) :
    ∃ d q, runP (k - 1) s0 = some (d, q) ∧ P d := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) s0 with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, ?_⟩
      exact hclosed d c p q h hc
end WilyCoyote.Solved
