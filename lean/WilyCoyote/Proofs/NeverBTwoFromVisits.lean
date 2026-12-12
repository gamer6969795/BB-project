import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.NeverBTwoAtCrossing

/-! WC-110: the five visit pieces give `NeverBTwoAtRightEnd`.
    The key invariant is `1 ≤ p + right.length` along the orbit, so a target
    with empty right cell sits at a positive cell; `last_crossing_safe` then
    supplies the crossing data consumed by `never_B_two_at_crossing`. -/

namespace WilyCoyote.Solved
open Sym St

theorem NeverBTwoFromVisits : Targets.NeverBTwoFromVisits := by
  intro hRF hBVD hEWZF hES hOAD c hreach hcB hright hhead
  rcases hreach with ⟨n, hrun⟩
  rcases reachable_at n c hrun with ⟨p, hc⟩
  have hn : 1 ≤ n := by
    by_cases h0 : n = 0
    · subst n
      unfold At at hc
      simp [runP] at hc
      rcases hc with ⟨hci, hpi⟩
      subst c
      exfalso
      simp [init] at hcB
    · omega
  have hp : 1 ≤ p := target_pos_of_at n c p hc hn hright
  exact never_B_two_from_visits_of_pos hBVD hEWZF hES hOAD c ⟨n, hrun⟩
    hcB hright hhead ⟨n, p, hc, hp⟩
end WilyCoyote.Solved
