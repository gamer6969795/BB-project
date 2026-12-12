import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Step-local predecessor of the terminal B-visit configuration. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_target_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hB : c.state = B) (hr : c.right = []) (h2 : c.head = s2) :
    d.state = A ∧ d.head = s0 ∧ d.right = [s2] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h hB hr h2 ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
