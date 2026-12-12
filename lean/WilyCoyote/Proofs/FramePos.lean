import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
namespace WilyCoyote.Solved
open Sym St

theorem stepP_frame_pub (c c' : Config) (p p' : Int) (l : List Sym)
    (h : stepP (c, p) = some (c', p')) (hne : c.left ≠ []) :
    stepP (⟨c.state, c.left ++ l, c.head, c.right⟩, p) =
      some (⟨c'.state, c'.left ++ l, c'.head, c'.right⟩, p') := by
  rcases c with ⟨s, l0, x, r⟩
  rcases c' with ⟨s', l1, x', r'⟩
  cases s <;> cases x <;> cases l0 <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    simp at hne
  all_goals
    rcases h with ⟨h1, hp'eq⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l1
    subst x'
    subst r'
    subst p'
    simp <;> omega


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
