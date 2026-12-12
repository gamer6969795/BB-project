import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.BackwardStep

/-! Reducing BVisitDanger to a step-local backward-closed invariant. -/

namespace WilyCoyote.Solved
open Sym St

theorem bvisit_danger_of_invariant (P : Config → Prop)
    (hclosed : ∀ d c p q, stepP (d, q) = some (c, p) → P c → P d)
    (htarget : ∀ (c : Config) (p : Int), c.state = B → c.head = s2 → c.right = [] → P c)
    (hstart : ∀ x r, (∀ y ∈ x :: r, y ≠ s0) →
      P ⟨B, [], x, r⟩ → Dangerous (x :: r)) :
    Targets.BVisitDanger := by
  intro x r hz k c p h _hsafe hB hr h2
  have go : ∀ m d e, runP m (⟨B, [], x, r⟩, 1) = some (d, e) → P d →
      P ⟨B, [], x, r⟩ := by
    intro m
    induction m with
    | zero =>
        intro d e hd hp
        simp [runP] at hd
        rcases hd with ⟨rfl, rfl⟩
        exact hp
    | succ m ih =>
        intro d e hd hp
        rcases backward_step hclosed (m + 1) d e (by omega) hd hp with ⟨d0, q, hd0, hpd0⟩
        exact ih d0 q hd0 hpd0
  exact hstart x r hz (go k c p h (htarget c p hB h2 hr))
end WilyCoyote.Solved
