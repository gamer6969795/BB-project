import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-092 `LeftEndFromOnlyA`

Bridge: if only state A visits the leftmost cell, that cell is never a 2.
By induction on run length: the leftmost cell changes only when the head moves
onto a fresh cell (where it reads 0), or inherits the previous leftmost cell,
or — when A writes on the leftmost cell and moves right — becomes the 1 that A
wrote. A being the only state allowed there rules out writing a 2 at the left end.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

@[simp] private theorem getLastD_default : ∀ (l : List Sym) (a b : Sym), l ≠ [] →
    l.getLast?.getD a = l.getLast?.getD b
  | [], _, _, h => by contradiction
  | x :: [], _, _, _ => by simp
  | x :: y :: ys, a, b, _ => by
    simpa using getLastD_default (y :: ys) a b (by simp)

@[simp] private theorem getLastD_cons_eq (x : Sym) (xs : List Sym) (a : Sym) :
    (x :: xs).getLast?.getD a = xs.getLast?.getD x := by
  cases xs with
  | nil => simp
  | cons y ys => exact getLastD_default (y :: ys) a x (by simp)

theorem LeftEndFromOnlyA : Targets.LeftEndFromOnlyA := by
  intro hOnlyA c hc
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [init]
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hdl : d.left.getLast?.getD d.head ≠ s2 := ih d hk
      have hOnly : d.left = [] → d.state = A := by
        intro h
        exact hOnlyA d ⟨k, hk⟩ h
      rcases d with ⟨q, l, x, r⟩
      cases q <;> cases x <;> cases l <;> cases r <;>
        simp [step, coyote, move] at hn ⊢ <;> subst hn <;> simp_all

end WilyCoyote.Solved