import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
import WilyCoyote.Proofs.HaltFromParts
/-!
# WC-063 `HaltOnlyAtRightEnd`

The machine can only reach its halting situation (state C reading 0) from B
reading a 2 on the rightmost visited cell. This is the `HaltFromParts` bridge
applied to the already-proved `CRunsShort` and `BTwoRightNotZero`. Since
`BTwoRightNotZero` is not yet on main, its proof is inlined below as a private
helper; all helper names are private so the branch is self-contained.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem hre_not_mem_tail {a : Sym} {l : List Sym} (h : a ∉ l) : a ∉ l.tail := by
  intro hm
  cases l with
  | nil => simp at hm
  | cons x xs =>
    simp at hm
    exact h (by simp [hm])

private def HREQ (c : Config) : Prop :=
  s0 ∉ c.right.tail ∧
  (c.state = A → s0 ∉ c.right) ∧
  (c.state = B → s0 ∉ c.right) ∧
  (c.state = C → c.head = s1 → s0 ∉ c.right)

private theorem hreq_all : ∀ c, Reachable c → HREQ c := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [HREQ, init]
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hd := ih d hk
      have hdshort : d.state = C → d.head = s1 → d.leftSym = s2 :=
        fun h1 h2 => CRunsShort d ⟨k, hk⟩ h1 h2
      rcases d with ⟨q, l, x, r⟩
      cases q <;> cases x <;> cases l <;> cases r <;>
        simp [step, coyote, move, HREQ] at hn hd hdshort ⊢ <;>
        subst hn <;> simp_all [HREQ, Config.leftSym]
      all_goals first | exact hre_not_mem_tail hd.1 | exact hre_not_mem_tail hd

private theorem hre_bTwo : Targets.BTwoRightNotZero := by
  intro c hc hB h2 hr
  have hQ := hreq_all c hc
  rcases c with ⟨q, l, x, r⟩
  simp only at hB h2 hr
  subst q
  subst x
  cases r with
  | nil => contradiction
  | cons a as =>
    simp [Config.rightSym]
    have hnzero : s0 ∉ a :: as := hQ.2.2.1 rfl
    intro ha
    apply hnzero
    simp [ha]

theorem HaltOnlyAtRightEnd : Targets.HaltOnlyAtRightEnd :=
  HaltFromParts CRunsShort hre_bTwo

end WilyCoyote.Solved