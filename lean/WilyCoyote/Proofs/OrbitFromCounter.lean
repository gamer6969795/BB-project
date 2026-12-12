import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.DangerousZero

/-! WC-113: from step 17 every B-entry word is a Counter word, so a safe
counter gives `OrbitAvoidsDanger`; the only earlier B-entry (step 1) is checked
by direct computation. -/

namespace WilyCoyote.Solved
open Sym St

theorem entry_early_or_late (n : Nat) (c d : Config)
    (hd : At n d 0) (hc : At (n + 1) c 1) (hB : c.state = B) :
    n = 0 ∨ 17 ≤ n + 1 := by
  by_cases hlate : 17 ≤ n + 1
  · exact Or.inr hlate
  · left
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨
        n = 14 ∨ n = 15 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals
      simp [At, runP, init, stepP, step, coyote, move] at hd hc hB
      try (subst c; simp at hB)

theorem OrbitFromCounter : Targets.OrbitFromCounter := by
  intro hmt hcs
  intro n c d hd hc hB
  rcases entry_early_or_late n c d hd hc hB with hn | hn
  · subst n
    have hd' := hd
    simp [At, runP, init] at hd'
    have hc' := hc
    simp [At, runP, init, stepP, step, coyote, move] at hc'
    subst c
    apply not_dangerous_of_mem_zero [s0]
    simp
  · exact hcs (c.head :: c.right) (hmt n c d hd hc hB hn)

end WilyCoyote.Solved
