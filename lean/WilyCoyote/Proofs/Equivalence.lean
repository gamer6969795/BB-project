import WilyCoyote.Targets
import WilyCoyote.Proofs.EquivalenceForward
import WilyCoyote.Proofs.EquivalenceBackward
/-!
# WC-006 `Equivalence`

The two holdouts #531 and #532 halt from the blank tape together: one
direction is WC-098, the other WC-099.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/
namespace WilyCoyote.Solved

theorem Equivalence : Targets.Equivalence := by
  constructor
  · exact EquivalenceForward
  · exact EquivalenceBackward

end WilyCoyote.Solved
