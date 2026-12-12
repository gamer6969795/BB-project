import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-094 `HaltFromParts`

Bridge: the halting characterization follows from two smaller invariants.
By `pre_halt`, a step into "state C reading 0" comes either from B reading 2
with a 0 to its right, or from C reading 1 with a 0 to its left.
  * The C case contradicts `CRunsShort` (C reading 1 must have a 2 to its left).
  * In the B case, `BTwoRightNotZero` forces the right cell not to be 0 unless
    the right list is empty — so the right list must be empty.
Machine facts come from the Busy Beaver Challenge community:
https://wiki.bbchallenge.org/wiki/Wily_Coyote
-/

namespace WilyCoyote.Solved
open Sym St

theorem HaltFromParts : Targets.HaltFromParts := by
  intro hCRS hB2 c c' hc hstep hC h0
  rcases pre_halt c c' hstep hC h0 with hB | hCcase
  · rcases hB with ⟨hBst, hhead, hright0⟩
    refine ⟨hBst, hhead, ?_⟩
    by_cases hempty : c.right = []
    · exact hempty
    · have hnot0 : c.rightSym ≠ s0 := hB2 c hc hBst hhead hempty
      exact (hnot0 hright0).elim
  · rcases hCcase with ⟨hCst, hhead, hleft0⟩
    have hleft2 : c.leftSym = s2 := hCRS c hc hCst hhead
    -- hleft0 : c.leftSym = s0, contradicting hleft2.
    rw [hleft0] at hleft2
    cases hleft2

end WilyCoyote.Solved