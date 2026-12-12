import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Once the danger automaton reads a zero it stays in its absorbing state 3,
so any word containing a zero is not dangerous. -/

namespace WilyCoyote.Solved
open Sym St

private theorem foldl_three (l : List Sym) : List.foldl dangerStep 3 l = 3 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a <;> simp [dangerStep, ih]

private theorem foldl_zero_mem (l : List Sym) (h : s0 ∈ l) :
    ∀ q : Nat, List.foldl dangerStep q l = 3 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      intro q
      simp at h
      rcases h with ha | hl
      · subst a
        cases q <;> simp [dangerStep, foldl_three]
      · have hil := ih hl (dangerStep q a)
        simpa [dangerStep] using hil

theorem dangerRun_eq_three_of_mem_zero (w : List Sym) (h : s0 ∈ w) : dangerRun w = 3 := by
  exact foldl_zero_mem w h 0

theorem not_dangerous_of_mem_zero (w : List Sym) (h : s0 ∈ w) : ¬ Dangerous w := by
  intro hd
  have h3 := dangerRun_eq_three_of_mem_zero w h
  unfold Dangerous at hd
  omega

theorem dangerRun_append (w u : List Sym) :
    dangerRun (w ++ u) = List.foldl dangerStep (dangerRun w) u := by
  simp [dangerRun]


theorem not_dangerous_counter_start : ¬ Dangerous [s1, s2, s2] := by
  unfold Dangerous dangerRun
  simp [dangerStep]


theorem dangerRun_cons_s1 (w : List Sym) :
    dangerRun (s1 :: w) = List.foldl dangerStep 1 w := by
  rfl

theorem dangerRun_cons_s2 (w : List Sym) :
    dangerRun (s2 :: w) = List.foldl dangerStep 2 w := by
  rfl

end WilyCoyote.Solved
