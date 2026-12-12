import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-116: the danger automaton reads words backwards

`Dangerous` is a four-state automaton. Encode, for a word `w`, which of the four
states accepts it as a four-bit mask. The mask always lies in `{0,1,2,4}`, and
the state reached by reading `w.reverse` is a function of that mask; both claims
are finite and are checked by `decide`. Since `psi 1 = 2`, acceptance is
preserved by reversal.

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
Based on the BBChallenge community decomposition (https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private def runFrom (q : Nat) (w : List Sym) : Nat := w.foldl dangerStep q

private def bit (w : List Sym) (q : Nat) : Nat := if runFrom q w = 2 then 1 else 0

private def mask (w : List Sym) : Nat :=
  bit w 0 + 2 * bit w 1 + 4 * bit w 2 + 8 * bit w 3

private def trans (m : Nat) (a : Sym) : Nat :=
  (if Nat.testBit m (dangerStep 0 a) then 1 else 0) +
  2 * (if Nat.testBit m (dangerStep 1 a) then 1 else 0) +
  4 * (if Nat.testBit m (dangerStep 2 a) then 1 else 0) +
  8 * (if Nat.testBit m (dangerStep 3 a) then 1 else 0)

private def psi : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 4 => 0
  | _ => 3

private def Good (m : Nat) : Prop := m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4

private theorem trans_good : ∀ (m : Nat) (a : Sym), Good m → Good (trans m a) := by
  intro m a hm
  rcases hm with rfl | rfl | rfl | rfl <;> cases a <;> simp [Good, trans, dangerStep, psi] <;> decide

private theorem trans_psi : ∀ (m : Nat) (a : Sym), Good m → psi (trans m a) = dangerStep (psi m) a := by
  intro m a hm
  rcases hm with rfl | rfl | rfl | rfl <;> cases a <;> simp [Good, trans, dangerStep, psi] <;> decide

private theorem mask_cons (a : Sym) (v : List Sym) : mask (a :: v) = trans (mask v) a := by
  unfold mask trans bit runFrom
  simp only [List.foldl_cons]
  by_cases h0 : List.foldl dangerStep 0 v = 2 <;>
  by_cases h1 : List.foldl dangerStep 1 v = 2 <;>
  by_cases h2 : List.foldl dangerStep 2 v = 2 <;>
  by_cases h3 : List.foldl dangerStep 3 v = 2 <;>
  cases a <;> simp [dangerStep, h0, h1, h2, h3, Nat.testBit] <;> omega

private theorem aux : ∀ w : List Sym, Good (mask w) ∧ runFrom 0 w.reverse = psi (mask w) := by
  intro w
  induction w with
  | nil => simp [Good, mask, bit, runFrom, psi]
  | cons a v ih =>
      constructor
      · rw [mask_cons]
        exact trans_good (mask v) a ih.1
      · rw [List.reverse_cons]
        unfold runFrom
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        change dangerStep (runFrom 0 v.reverse) a = psi (mask (a :: v))
        rw [ih.2, mask_cons]
        exact (trans_psi (mask v) a ih.1).symm

private theorem mask_one_iff (w : List Sym) : runFrom 0 w = 2 ↔ mask w = 1 := by
  constructor
  · intro h
    rcases (aux w).1 with hm | hm | hm | hm <;>
      by_cases h0 : runFrom 0 w = 2 <;>
      simp [mask, bit, h0] at hm ⊢ <;> omega
  · intro hm
    by_cases h0 : runFrom 0 w = 2
    · exact h0
    · unfold mask at hm
      simp [bit, h0] at hm
      omega

-- WC-116
 theorem DangerReverse : Targets.DangerReverse := by
  intro w
  unfold Dangerous dangerRun
  change runFrom 0 w = 2 ↔ runFrom 0 w.reverse = 2
  constructor
  · intro h
    rw [(aux w).2]
    have hm := (mask_one_iff w).mp h
    simp [hm, psi]
  · intro h
    apply (mask_one_iff w).mpr
    have hr := (aux w).2
    rw [hr] at h
    rcases (aux w).1 with hm | hm | hm | hm <;> simp [hm, psi] at h ⊢
end WilyCoyote.Solved
