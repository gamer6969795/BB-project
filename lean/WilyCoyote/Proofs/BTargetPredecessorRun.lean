import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.BTargetPredecessor

/-! Lifting the step-local B-target predecessor to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem bvisit_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hB : c.state = B) (hr : c.right = []) (h2 : c.head = s2) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      d.state = A ∧ d.head = s0 ∧ d.right = [s2] ∧ p = q + 1 := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      · exact b_target_pred d c p q (by simpa [stepP] using h) hB hr h2
end WilyCoyote.Solved
