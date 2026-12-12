import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-091 `OnlyAFromCNeverLeft`

Bridge: keeping state C off the left end is enough to conclude that only state A
ever stands there. B is excluded by `bLeftIsOne` (entering B always puts a 1 just
left of the head, but at the left end that cell is the blank 0); C is excluded by
the hypothesis itself. Machine facts come from the Busy Beaver Challenge
community: https://wiki.bbchallenge.org/wiki/Wily_Coyote
-/

namespace WilyCoyote.Solved
open Sym St

theorem OnlyAFromCNeverLeft : Targets.OnlyAFromCNeverLeft := by
  intro hC c hc hleft
  cases hst : c.state with
  | A => rfl
  | B =>
    have hb : c.leftSym = s1 := bLeftIsOne c hc hst
    simp [Config.leftSym, hleft] at hb
  | C =>
    have hcne : c.left ≠ [] := hC c hc hst
    exact (hcne hleft).elim

end WilyCoyote.Solved