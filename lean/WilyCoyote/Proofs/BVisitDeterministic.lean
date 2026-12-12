import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-114: a B-visit has only one possible result

Two first returns to cell 0 from the same B-visit start must happen at the same
step (otherwise one of them violates the other's "first return" hypothesis),
and `runP` is a function, so the resulting words agree.

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
Based on the BBChallenge community decomposition (https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem BVisitDeterministic : Targets.BVisitDeterministic := by
  intro w v v' hv hv'
  rcases hv with ⟨k, c, hk, hmin, hc⟩
  rcases hv' with ⟨k', c', hk', hmin', hc'⟩
  have heq : k = k' := by
    by_cases hlt : k < k'
    · have hbad := hmin' k hlt c 0 hk
      omega
    · by_cases hlt' : k' < k
      · have hbad := hmin k' hlt' c' 0 hk'
        omega
      · omega
  subst k'
  have hcc : c = c' := by
    have hk0 : runP k (⟨B, [], w.headD s0, w.tail⟩, 1) = some (c, 0) := by
      simpa [List.headD] using hk
    rw [hk0] at hk'
    cases hk'
    rfl
  subst c'
  rw [← hc, ← hc']
end WilyCoyote.Solved
