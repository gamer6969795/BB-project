import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-077 `ShiftWalkRight`

Shift rule, walking right: from state C reading a 1 with `2, 1` immediately to its
left, the machine crosses `(2 1)ᵏ` sitting to its right in exactly `4k` steps and
leaves the tape otherwise unchanged.

Proved by induction on `k`. The single 4-step cycle is the library lemma
`walk_one_cycle` (the `k = 1` case); the induction peels one cycle off with
`run_add`, applies the induction hypothesis to the remaining `4k` steps, and
re-associates the appended `(2 1)` block with `twoOne_append_one`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

/-- Appending one `(2 1)` block to the end of `(2 1)ⁿ` gives `(2 1)ⁿ⁺¹`. -/
theorem twoOne_append_one (n : Nat) : twoOne n ++ [s2, s1] = twoOne (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : twoOne (n + 1) = s2 :: s1 :: twoOne n := rfl
    have h2 : twoOne (n + 2) = s2 :: s1 :: twoOne (n + 1) := rfl
    rw [h1, h2]
    simp only [List.cons_append]
    rw [ih]

theorem ShiftWalkRight : Targets.ShiftWalkRight := by
  intro k
  induction k with
  | zero =>
    intro l r
    simp [run, twoOne]
  | succ k ih =>
    intro l r
    -- 4·(k+1) = 4 + 4·k, so we can peel one 4-step cycle off the front.
    have hN : 4 * (k + 1) = 4 + 4 * k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    -- One rightward walk cycle (library base case), consuming the leading `2, 1`.
    have h4 : run coyote 4 ⟨C, s2 :: s1 :: l, s1, twoOne (k + 1) ++ r⟩
            = some ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩ :=
      walk_one_cycle l (twoOne k ++ r)
    -- `(some x).bind f = f x`.
    have hbind : (some ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩ : Option Config).bind
            (run coyote (4 * k)) = run coyote (4 * k) ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩ := rfl
    -- Induction hypothesis applied to the configuration after the first cycle.
    have hih : run coyote (4 * k) ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩
             = some ⟨C, twoOne (k + 1) ++ (s2 :: s1 :: l), s1, r⟩ :=
      ih (s2 :: s1 :: l) r
    -- Re-associate: `(2 1)ᵏ⁺¹ ++ (2 1) ++ l = (2 1)ᵏ⁺² ++ l`.
    have hfinal : twoOne (k + 1) ++ (s2 :: s1 :: l) = twoOne (k + 2) ++ l := by
      rw [show (s2 :: s1 :: l) = [s2, s1] ++ l from rfl, ← List.append_assoc, twoOne_append_one]
    calc
      run coyote (4 * (k + 1)) ⟨C, s2 :: s1 :: l, s1, twoOne (k + 1) ++ r⟩
        = run coyote (4 + 4 * k) ⟨C, s2 :: s1 :: l, s1, twoOne (k + 1) ++ r⟩ := by rw [hN]
      _ = (run coyote 4 ⟨C, s2 :: s1 :: l, s1, twoOne (k + 1) ++ r⟩).bind (run coyote (4 * k)) := by rw [run_add]
      _ = (some ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩).bind (run coyote (4 * k)) := by rw [h4]
      _ = run coyote (4 * k) ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, twoOne k ++ r⟩ := by rw [hbind]
      _ = some ⟨C, twoOne (k + 1) ++ (s2 :: s1 :: l), s1, r⟩ := by rw [hih]
      _ = some ⟨C, twoOne (k + 2) ++ l, s1, r⟩ := by rw [hfinal]

end WilyCoyote.Solved