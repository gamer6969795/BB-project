import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.RunFrameBack

/-! WC-110 at a late last crossing (step at least 6).  Once the head has made
    its last cell-0 to cell-1 crossing, a target `B,s2,[]` is impossible: a
    B-entry makes the visited word dangerous, and a C-entry either has no B at
    cell 1 in the next three steps or leaves the safe region at cell 0. -/

namespace WilyCoyote.Solved
open Sym St

theorem never_B_two_at_crossing (hBVD : Targets.BVisitDanger) (hEWZF : Targets.EntryWordsZeroFree)
    (hES : Targets.EntryShape) (hOAD : Targets.OrbitAvoidsDanger) :
    ∀ n c p m d e, At n c p → c.state = B → c.right = [] → c.head = s2 → 1 ≤ p →
      m < n → At m d 0 → At (m + 1) e 1 →
      (∀ j f q, m + 1 ≤ j → j < n → At j f q → 1 ≤ q) →
      6 ≤ m + 1 → False := by
  intro n c p m d e hc hcB hright hhead hp hm hd he hpos h6
  have hm1 : m + 1 ≤ n := by omega
  have hc' : At (m + 1 + (n - (m + 1))) c p := by
    rwa [Nat.add_sub_of_le hm1]
  have hrun_seg : runP (n - (m + 1)) (e, 1) = some (c, p) := by
    exact runP_of_at_add (m + 1) (n - (m + 1)) e c 1 p he hc'
  have hsafe_seg : ∀ j ≤ n - (m + 1), ∀ f q, runP j (e, 1) = some (f, q) → 1 ≤ q := by
    intro j hj f q hjrun
    have hat : At (m + 1 + j) f q := at_add (m + 1) j e f 1 q he hjrun
    by_cases hjEq : m + 1 + j = n
    · have hu := at_unique n f q c p (by rwa [hjEq] at hat) hc
      rcases hu with ⟨_, hqp⟩
      rw [hqp]
      exact hp
    · have hjlt : m + 1 + j < n := by omega
      exact hpos (m + 1 + j) f q (by omega) hjlt hat
  have hentry := entry_shape_apply hES m e d hd he h6
  rcases hentry with hBentry | hC'
  · have hz : ∀ y ∈ e.head :: e.right, y ≠ s0 := hEWZF m e d hd he hBentry (by omega)
    have hecfg : e = ⟨B, e.left, e.head, e.right⟩ := by
      rcases e with ⟨es, el, ex, er⟩
      simp at hBentry
      subst es
      rfl
    rw [hecfg] at hrun_seg hsafe_seg
    have hdan := b_visit_danger_with_left hBVD (n - (m + 1)) e.head e.right e.left c p
      hz hrun_seg hsafe_seg hcB hright hhead
    exact hOAD m e d hd he hBentry hdan
  · rcases hC' with ⟨hCe, hchead, hright_ne, hrsym⟩
    rcases hrightEq : e.right with _ | ⟨b, r⟩
    · exact hright_ne hrightEq
    · have hb0 : b ≠ s0 := by
        rcases e with ⟨es, el, ex, er⟩
        simp at hrightEq hrsym
        subst er
        rw [rightSym_cons] at hrsym
        exact hrsym
      by_cases hsmall : n ≤ m + 3
      · have hjle : n - (m + 1) ≤ 3 := by omega
        have hat : At (m + 1 + (n - (m + 1))) c p := hc'
        have hno := c_visit_no_B_safe m d e b r hd he hCe hchead hrightEq hb0
          (n - (m + 1)) c p hjle hat hp
        exact hno hcB
      · rcases c_visit_three_zero m d e b r hd he hCe hchead hrightEq hb0 with ⟨f, hrun3, hf⟩
        have hat3 : At (m + 1 + 3) f 0 := at_add (m + 1) 3 e f 1 0 he hrun3
        by_cases heqN : m + 1 + 3 = n
        · have hu := at_unique n f 0 c p (by rwa [heqN] at hat3) hc
          rcases hu with ⟨_, h0p⟩
          omega
        · have hlt : m + 1 + 3 < n := by omega
          have hbad := hpos (m + 1 + 3) f 0 (by omega) hlt hat3
          omega
end WilyCoyote.Solved
