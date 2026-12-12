import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-096 `GoalFromParts`

Bridge: the halting characterization plus the heart of the problem give the main
goal (Wily Coyote never halts).

By induction on the number of steps we show two things at once: the run has not
halted, and no configuration reached in that many steps is "state C reading 0".
The second fails because any such C was entered from a B reading 2 at the right
end (`HaltOnlyAtRightEnd`), which `NeverBTwoAtRightEnd` forbids.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem GoalFromParts : Targets.GoalFromParts := by
  intro hHalt hNever
  intro hHalts
  rcases hHalts with ⟨n, hn⟩
  have S : ∀ n, run coyote n init ≠ none ∧
      (∀ c, run coyote n init = some c → c.state = C → c.head ≠ s0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [run]
      · intro c hc hC
        simp only [run, Option.some.injEq] at hc
        subst c
        simp [init] at hC
    | succ n ih =>
      constructor
      · intro hnone
        rw [run_succ_last] at hnone
        cases hr : run coyote n init with
        | none => exact ih.1 hr
        | some c =>
          have hstep : step coyote c = none := by simpa [hr] using hnone
          have hcfg : c.state = C ∧ c.head = s0 := (step_coyote_none_iff c).mp hstep
          exact (ih.2 c hr hcfg.1) hcfg.2
      · intro c' hc' hC' h0'
        rw [run_succ_last] at hc'
        cases hr : run coyote n init with
        | none => exact (ih.1 hr).elim
        | some c =>
          have hstep : step coyote c = some c' := by simpa [hr] using hc'
          have hparts := hHalt c c' ⟨n, hr⟩ hstep hC' h0'
          rcases hparts with ⟨hB, hhead2, hright⟩
          have hne := hNever c ⟨n, hr⟩ hB hright
          exact hne hhead2
  exact (S n).1 hn

end WilyCoyote.Solved