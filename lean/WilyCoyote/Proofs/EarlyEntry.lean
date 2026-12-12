import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! The only B-entry before step 17 is the step-1 entry. -/

namespace WilyCoyote.Solved
open Sym St

theorem entry_at_one (c d : Config) (_hd : At 0 d 0) (hc : At 1 c 1)
    (_hB : c.state = B) : c = ⟨B, [s1], s0, []⟩ := by
  have hc' := hc
  simp [At, runP, init, stepP, coyote, move] at hc'
  exact hc'.symm
end WilyCoyote.Solved
