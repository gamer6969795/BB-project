import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.AS0S2Predecessor

/-! Lifting the second backward predecessor classification to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem a_s0_s2_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hA : c.state = A) (h0 : c.head = s0) (hr : c.right = [s2]) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      ((d.state = A ∧ d.head = s1 ∧ d.right = [] ∧ p = q - 1) ∨
       (d.state = B ∧ d.head = s0 ∧ d.right = [] ∧ p = q - 1) ∨
       (d.state = B ∧ d.head = s1 ∧ d.right = [s0, s2] ∧ p = q + 1) ∨
       (d.state = C ∧ d.head = s2 ∧ d.right = [s0, s2] ∧ p = q + 1)) := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      exact a_s0_s2_pred2 d c p q h hA h0 hr
end WilyCoyote.Solved
