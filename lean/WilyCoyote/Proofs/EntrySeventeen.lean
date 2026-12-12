import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! The first non-initial B-entry (step 17) has word [s1,s2,s2]. -/

namespace WilyCoyote.Solved
open Sym St

theorem entry_17 : runP 17 (init, 0) = some (⟨B, [s1, s2, s1], s1, [s2, s2]⟩, 1) := by
  simp [runP, init, stepP, coyote, move]
end WilyCoyote.Solved
