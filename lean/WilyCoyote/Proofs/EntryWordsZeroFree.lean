import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
import WilyCoyote.Proofs.RightZeroLocations
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# WC-107 `EntryWordsZeroFree`

After the first step, every B-visit starts on a word with no 0s. An entry is one
step from cell 0 to cell 1. The only Coyote transition that moves right into B is
`A` reading 0, so an entry into B at cell 1 comes from a configuration `d` at cell
0 in state A reading 0, and the B-visit's word `c.head :: c.right` is exactly
`d.right`. Two already-proved invariants finish the job:

* `rightZero_reachable` (`RightZeroLocations`) rules out zeros at index ≥ 1 of
  `d.right`, and allows a zero at its head only in state C reading 2 — impossible
  here because `d.state = A`;
* right-end monotonicity gives `c.hiCell p ≥ 1` from step 1 on, hence at cell 0
  the right list is nonempty whenever `n ≥ 1`. This excludes the blank read at
  step 0, the only reachable A-reading-0 configuration with an empty right list.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem hi_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.hiCell p ≤ c'.hiCell q := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.hiCell] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp <;> omega

private theorem hi_at_one : ∀ k c p, At (k + 1) c p → 1 ≤ c.hiCell p := by
  intro k
  induction k with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, move, Config.hiCell]
  | succ j ih =>
      intro c p h
      unfold At at h
      rw [runP_succ_last] at h
      cases hk : runP (j + 1) (init, 0) with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          rcases b with ⟨c', p'⟩
          have hb := ih c' p' hk
          have hs := hi_step_ge c' c p' p h
          omega

private theorem tail_zero_free : ∀ (x : Sym) (l : List Sym),
    (∀ j, 1 ≤ j → j < (x :: l).length → (x :: l).getD j s0 ≠ s0) →
    ∀ y ∈ l, y ≠ s0
  | x, [], hz, y, hy => by simp at hy
  | x, a :: as, hz, y, hy => by
      have ha : a ≠ s0 := by
        have h := hz 1 (by omega) (by simp)
        simpa using h
      have hz' : ∀ j, 1 ≤ j → j < (a :: as).length → (a :: as).getD j s0 ≠ s0 := by
        intro j hj hjlt
        have h := hz (j + 1) (by omega) (by simp at hjlt ⊢; omega)
        simpa using h
      simp at hy
      rcases hy with rfl | hy
      · exact ha
      · exact tail_zero_free a as hz' y hy

private theorem step_facts (d c : Config) (h : stepP (d, 0) = some (c, 1))
    (hB : c.state = B) (hrne : d.right ≠ []) :
    d.state = A ∧ d.head = s0 ∧ c.head :: c.right = d.right := by
  rcases d with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases r <;> simp [stepP, coyote, move] at h
  all_goals
    cases h
    simp_all

theorem EntryWordsZeroFree : Targets.EntryWordsZeroFree := by
  intro n c d hd0 hc1 hB hn2
  have hn1 : 1 ≤ n := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn1
  rw [Nat.add_comm] at hk
  subst n
  have hdright_ne : d.right ≠ [] := by
    have hh := hi_at_one k d 0 hd0
    simp [Config.hiCell] at hh
    intro hnil
    rw [hnil] at hh
    simp at hh
  have hrun : run coyote (k + 1) init = some d := runP_reachable (k + 1) init d 0 0 hd0
  have hdz : RightZeroOK d := rightZero_reachable CRunsShort (k + 1) d hrun
  unfold At at hc1
  rw [runP_succ_last] at hc1
  cases hp : runP (k + 1) (init, 0) with
  | none => simp [hp] at hc1
  | some b =>
      simp only [hp, Option.bind_some] at hc1
      rcases b with ⟨e, pe⟩
      have hd0' := hd0
      unfold At at hd0'
      rw [hp] at hd0'
      simp at hd0'
      rcases hd0' with ⟨hed, hpe⟩
      subst e
      subst pe
      have hstep : stepP (d, 0) = some (c, 1) := hc1
      rcases step_facts d c hstep hB hdright_ne with ⟨hdst, _, hcr⟩
      have hhead : d.right.head? ≠ some s0 := by
        intro hh
        have hcstate := hdz.2 hh
        rw [hdst] at hcstate
        cases hcstate.1
      have htailnz : ∀ y ∈ d.right.tail, y ≠ s0 := by
        cases hr : d.right with
        | nil => simp
        | cons a as =>
            simpa [hr] using tail_zero_free a as (by simpa [hr] using hdz.1)
      have hrightnz : ∀ y ∈ d.right, y ≠ s0 := by
        cases hr : d.right with
        | nil => contradiction
        | cons a as =>
            simp [hr] at hhead htailnz ⊢
            exact ⟨hhead, htailnz⟩
      rw [hcr]
      exact hrightnz

end WilyCoyote.Solved
