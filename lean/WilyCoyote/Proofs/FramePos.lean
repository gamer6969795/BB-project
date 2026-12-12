import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
namespace WilyCoyote.Solved
open Sym St

theorem stepP_frame_empty_pub (c c' : Config) (p' : Int) (l : List Sym)
    (hp1 : 1 ≤ p') (h : stepP (c, 1) = some (c', p')) (hnil : c.left = []) :
    stepP (⟨c.state, l, c.head, c.right⟩, 1) =
      some (⟨c'.state, c'.left ++ l, c'.head, c'.right⟩, p') := by
  rcases c with ⟨s, ll, x, r⟩
  rcases c' with ⟨s', ll', x', r'⟩
  simp at hnil
  subst ll
  cases s <;> cases x <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨h1, hp'eq⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst ll'
    subst x'
    subst r'
    subst p'
    simp <;> omega

end WilyCoyote.Solved
