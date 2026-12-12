import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-078 `ShiftSweepLeft`

Shift rule, sweeping left: state A crosses `(2 1)ᵏ` (reading a 1) or `(1 2)ᵏ`
(reading a 2) leftward in exactly `2k` steps, swapping every 1 and 2 it passes.

Both halves are proved by induction on `k`. Each step peels off one 2-step piece
with `run_add` plus the library base case `sweep_one_cell`, applies the induction
hypothesis to the remaining `2k` steps, and re-associates the appended block with
the two `…append` helper lemmas below.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

/-- Appending one `(2 1)` block to `(2 1)ⁿ` gives `(2 1)ⁿ⁺¹`. -/
private theorem swl_twoOne_append (n : Nat) : twoOne n ++ [s2, s1] = twoOne (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : twoOne (n + 1) = s2 :: s1 :: twoOne n := rfl
    have h2 : twoOne (n + 2) = s2 :: s1 :: twoOne (n + 1) := rfl
    rw [h1, h2]
    simp only [List.cons_append]
    rw [ih]

/-- Appending one `(1 2)` block to `(1 2)ⁿ` gives `(1 2)ⁿ⁺¹`. -/
private theorem swl_oneTwo_append (n : Nat) : oneTwo n ++ [s1, s2] = oneTwo (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : oneTwo (n + 1) = s1 :: s2 :: oneTwo n := rfl
    have h2 : oneTwo (n + 2) = s1 :: s2 :: oneTwo (n + 1) := rfl
    rw [h1, h2]
    simp only [List.cons_append]
    rw [ih]

theorem ShiftSweepLeft : Targets.ShiftSweepLeft := by
  intro k
  induction k with
  | zero =>
    intro l r
    constructor <;> simp [run, twoOne, oneTwo]
  | succ k ih =>
    intro l r
    -- 2·(k+1) = 2 + 2·k, so one 2-step piece can be peeled off the front.
    have hN : 2 * (k + 1) = 2 + 2 * k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    constructor
    · -- First half: crossing `(2 1)ᵏ⁺¹` leftward while reading 1.
      have ht : twoOne (k + 1) ++ l = s2 :: s1 :: (twoOne k ++ l) := rfl
      have hcycle : run coyote 2 ⟨A, twoOne (k + 1) ++ l, s1, r⟩
                  = some ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩ := by
        rw [ht]
        exact (sweep_one_cell (twoOne k ++ l) r).1
      have hbind : (some ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩ : Option Config).bind
              (run coyote (2 * k)) = run coyote (2 * k) ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩ := rfl
      have hih : run coyote (2 * k) ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩
               = some ⟨A, l, s1, oneTwo k ++ (s1 :: s2 :: r)⟩ :=
        (ih l (s1 :: s2 :: r)).1
      have hone : oneTwo k ++ (s1 :: s2 :: r) = oneTwo (k + 1) ++ r := by
        rw [show (s1 :: s2 :: r) = [s1, s2] ++ r from rfl, ← List.append_assoc, swl_oneTwo_append]
      calc
        run coyote (2 * (k + 1)) ⟨A, twoOne (k + 1) ++ l, s1, r⟩
          = run coyote (2 + 2 * k) ⟨A, twoOne (k + 1) ++ l, s1, r⟩ := by rw [hN]
        _ = (run coyote 2 ⟨A, twoOne (k + 1) ++ l, s1, r⟩).bind (run coyote (2 * k)) := by rw [run_add]
        _ = (some ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩).bind (run coyote (2 * k)) := by rw [hcycle]
        _ = run coyote (2 * k) ⟨A, twoOne k ++ l, s1, s1 :: s2 :: r⟩ := by rw [hbind]
        _ = some ⟨A, l, s1, oneTwo k ++ (s1 :: s2 :: r)⟩ := by rw [hih]
        _ = some ⟨A, l, s1, oneTwo (k + 1) ++ r⟩ := by rw [hone]
    · -- Second half: crossing `(1 2)ᵏ⁺¹` leftward while reading 2.
      have ht : oneTwo (k + 1) ++ l = s1 :: s2 :: (oneTwo k ++ l) := rfl
      have hcycle : run coyote 2 ⟨A, oneTwo (k + 1) ++ l, s2, r⟩
                  = some ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩ := by
        rw [ht]
        exact (sweep_one_cell (oneTwo k ++ l) r).2
      have hbind : (some ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩ : Option Config).bind
              (run coyote (2 * k)) = run coyote (2 * k) ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩ := rfl
      have hih : run coyote (2 * k) ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩
               = some ⟨A, l, s2, twoOne k ++ (s2 :: s1 :: r)⟩ :=
        (ih l (s2 :: s1 :: r)).2
      have htwo : twoOne k ++ (s2 :: s1 :: r) = twoOne (k + 1) ++ r := by
        rw [show (s2 :: s1 :: r) = [s2, s1] ++ r from rfl, ← List.append_assoc, swl_twoOne_append]
      calc
        run coyote (2 * (k + 1)) ⟨A, oneTwo (k + 1) ++ l, s2, r⟩
          = run coyote (2 + 2 * k) ⟨A, oneTwo (k + 1) ++ l, s2, r⟩ := by rw [hN]
        _ = (run coyote 2 ⟨A, oneTwo (k + 1) ++ l, s2, r⟩).bind (run coyote (2 * k)) := by rw [run_add]
        _ = (some ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩).bind (run coyote (2 * k)) := by rw [hcycle]
        _ = run coyote (2 * k) ⟨A, oneTwo k ++ l, s2, s2 :: s1 :: r⟩ := by rw [hbind]
        _ = some ⟨A, l, s2, twoOne k ++ (s2 :: s1 :: r)⟩ := by rw [hih]
        _ = some ⟨A, l, s2, twoOne (k + 1) ++ r⟩ := by rw [htwo]

end WilyCoyote.Solved