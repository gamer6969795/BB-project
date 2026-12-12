import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
/-!
# WC-040 `NoInteriorZero`

Apart from the cell under the head, at most one visited cell holds a 0, and it
is at most two cells from the head.  A state/head-split invariant tracks the
exact zero position: state A has the zero at `left[0]` at worst, B reading 0 at
`left[1]`, C reading 2 at `right[0]`, and all other configurations are
zero-free on both sides.  A small correlation fact (an A reading 0 whose left
neighbour is 0 must also have right neighbour 0) closes the induction.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St
set_option linter.unusedSimpArgs false
@[simp] private theorem ite_one_le (P : Prop) [Decidable P] : (if P then 1 else 0 : Nat) ≤ 1 := by by_cases h : P <;> simp [h]

private theorem mem_tail {a : Sym} {l : List Sym} : a ∈ l.tail → a ∈ l := by
  cases l with | nil => simp | cons x xs => intro h; simp at h ⊢; exact Or.inr h
private theorem mem_drop_succ {a : Sym} {l : List Sym} {n : Nat} : a ∈ l.drop (n + 1) → a ∈ l.drop n := by
  intro h; have h' : a ∈ (l.drop n).drop 1 := by rw [List.drop_drop]; simpa [Nat.add_comm] using h
  cases hdl : l.drop n with | nil => simp [hdl] at h' | cons x xs => simp [hdl] at h' ⊢; exact Or.inr h'
private theorem mem_of_headD_eq {a : Sym} {l : List Sym} (h : l.head?.getD a = a) : a ∈ l ∨ l = [] := by
  cases l with
  | nil => exact Or.inr rfl
  | cons x xs => simp at h ⊢; exact Or.inl h.symm
private theorem mem_tail_of_drop2 {a : Sym} {l : List Sym} (h : a ∈ l.drop 2) : a ∈ l.tail := by
  cases l with
  | nil => simp at h
  | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys => simp at h ⊢; exact Or.inr h
private theorem mem_drop_two {a : Sym} {l : List Sym} : a ∈ l.drop 2 → a ∈ l := fun h => mem_drop_succ (mem_drop_succ h)
private theorem nm_drop_succ {a : Sym} {l : List Sym} {n : Nat} (h : a ∉ l.drop n) : a ∉ l.drop (n + 1) := by intro hm; exact h (mem_drop_succ hm)

private def P (c : Config) : Prop :=
  (c.state = A → s0 ∉ c.left.drop 1 ∧ s0 ∉ c.right) ∧
  (c.state = B → c.head = s0 → s0 ∉ c.left.drop 2 ∧ List.count s0 (c.left.take 2) ≤ 1 ∧ s0 ∉ c.right) ∧
  (c.state = B → c.head ≠ s0 → s0 ∉ c.left ∧ s0 ∉ c.right) ∧
  (c.state = C → c.head = s1 → s0 ∉ c.left ∧ s0 ∉ c.right) ∧
  (c.state = C → c.head = s2 → s0 ∉ c.left ∧ s0 ∉ c.right.drop 1) ∧
  (c.state = C → c.head = s0 → s0 ∉ c.left ∧ s0 ∉ c.right) ∧
  (c.state = A → c.head = s0 → c.left ≠ [] → c.leftSym = s0 → c.rightSym = s0)

private theorem p_all : ∀ c, Reachable c → P c := by
  intro c hc; obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero => simp only [run, Option.some.injEq] at hn; subst c; simp [P, init]
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hd := ih d hk
      have hdshort : d.state = C → d.head = s1 → d.leftSym = s2 := fun h1 h2 => CRunsShort d ⟨k,hk⟩ h1 h2
      have hdbLeft : d.state = B → d.leftSym = s1 := fun h => bLeftIsOne d ⟨k,hk⟩ h
      rcases d with ⟨q,l,x,r⟩
      cases q <;> cases x <;> cases l <;> cases r <;>
        simp [step, coyote, move, P, Config.leftSym, List.count_cons] at hn hd hdshort ⊢ <;> subst hn
      all_goals simp [P, Config.leftSym, List.count_cons] at ⊢
      all_goals
        repeat' constructor
        all_goals
          try (intro hh; have hc := hd.2 hh.symm; simp [Config.leftSym, Config.rightSym] at hc; contradiction)
          try (intro hh; have hc := hd.2.2 hh.symm; simp [Config.leftSym, Config.rightSym] at hc; contradiction)
          try (intro hm; exact hd.2 (mem_tail hm))
          try (intro hm; exact hd.1 (mem_tail hm))
          try (intro h; intro hm; exact hd.2 (mem_tail hm))
          try (intro h; exact fun hm => hd.2 (mem_tail hm))
          try (intro h; exact fun hm => hd.1 (mem_tail hm))
          try exact fun hm => hd (mem_tail hm)
          try exact fun hm => hd.1 (mem_tail hm)
          try exact fun hm => hd.2 (mem_tail hm)
          try exact fun hm => hd.2.1 (mem_tail hm)
          try exact fun hm => hd.2.2 (mem_tail hm)
          try exact nm_drop_succ hd
          try exact nm_drop_succ hd.1
          try exact nm_drop_succ hd.2
          try (intro h; simp_all [Config.leftSym])
          try (intro hh; have hc := hd.2 hh.symm; simp [Config.leftSym, Config.rightSym] at hc; contradiction)
          try (intro hh; have hc := hd.2.2 hh.symm; simp [Config.leftSym, Config.rightSym] at hc; contradiction)
          try (intro hm; exact hd.2 (mem_tail hm))
          try (intro hm; exact hd.1 (mem_tail hm))
          try (intro h; intro hm; exact hd.2 (mem_tail hm))
          try (intro h; exact fun hm => hd.2 (mem_tail hm))
          try (simpa [hdbLeft] using hd)
          try simp_all
          try omega
          try (intro h1; intro h2; intro h3; intro h4; simp_all [Config.leftSym])
          try (intro hne hhd; have hm := mem_of_headD_eq hhd; simp_all [Config.leftSym])
          try (intro hne hhd; have hm := mem_of_headD_eq hhd; exact False.elim (by omega))
          try (intro h1; intro h2; intro h3; intro h4; cases _ <;> simp_all [Config.leftSym])
          try (simp_all [Config.leftSym]; contradiction)
          try (simp_all [Config.leftSym])

private theorem count_eq_zero_of_not_mem {l : List Sym} (h : s0 ∉ l) : List.count s0 l = 0 := by
  exact (List.count_eq_zero).2 h

private theorem count_le_one_of_tail {l : List Sym} (h : s0 ∉ l.tail) : List.count s0 l ≤ 1 := by
  cases l with
  | nil => simp
  | cons a as =>
      simp at h
      rw [List.count_cons, count_eq_zero_of_not_mem h]
      by_cases hb : (a == s0) = true <;> simp [hb]

private theorem count_take2_eq {l : List Sym} (h : s0 ∉ l.drop 2) :
    List.count s0 l = List.count s0 (l.take 2) := by
  have h' := List.take_append_drop 2 l
  calc
    List.count s0 l = List.count s0 (l.take 2 ++ l.drop 2) := by rw [h']
    _ = List.count s0 (l.take 2) := by rw [List.count_append, count_eq_zero_of_not_mem h, Nat.add_zero]

theorem NoInteriorZero : Targets.NoInteriorZero := by
  intro c hc
  have hP := p_all c hc
  rcases c with ⟨q, l, x, r⟩
  cases q with
  | A =>
      cases x with
      | s0 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.1.2]
            exact count_le_one_of_tail hP.1.1
          · constructor
            · intro y hy hs; subst y; exact hP.1.1 (mem_tail_of_drop2 hy)
            · intro y hy hs; subst y; exact hP.1.2 (mem_drop_two hy)
      | s1 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2]
            exact count_le_one_of_tail hP.1
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_tail_of_drop2 hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
      | s2 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2]
            exact count_le_one_of_tail hP.1
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_tail_of_drop2 hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
  | B =>
      cases x with
      | s0 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2.2]
            rw [count_take2_eq hP.1]
            exact hP.2.1
          · constructor
            · intro y hy hs; subst y; exact hP.1 hy
            · intro y hy hs; subst y; exact hP.2.2 (mem_drop_two hy)
      | s1 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2, count_eq_zero_of_not_mem hP.1]
            simp
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_drop_two hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
      | s2 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2, count_eq_zero_of_not_mem hP.1]
            simp
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_drop_two hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
  | C =>
      cases x with
      | s0 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2, count_eq_zero_of_not_mem hP.1]
            simp
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_drop_two hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
      | s1 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.2, count_eq_zero_of_not_mem hP.1]
            simp
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_drop_two hy)
            · intro y hy hs; subst y; exact hP.2 (mem_drop_two hy)
      | s2 =>
          simp [P, Config.leftSym, Config.rightSym] at hP ⊢
          constructor
          · rw [count_eq_zero_of_not_mem hP.1]
            simpa using count_le_one_of_tail hP.2
          · constructor
            · intro y hy hs; subst y; exact hP.1 (mem_drop_two hy)
            · intro y hy hs; subst y; exact hP.2 (mem_tail_of_drop2 hy)

end WilyCoyote.Solved
