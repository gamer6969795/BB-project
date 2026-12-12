import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
/-!
# WC-093 `BTwoRightNotZero`

When B reads a 2 somewhere other than the right end, the cell to its right is
not 0.

The key invariant, proved simultaneously by induction on run length, is that the
list of visited cells to the right of the head contains no 0 except possibly at
its very first cell (which only C reading 2 can hold — the 0 it just wrote).
In particular A, B, and C reading 1 have a completely zero-free right list, so
a B reading 2 with a nonempty right list cannot see a 0 on its right.
`CRunsShort` (already proved upstream) is used for the C-reading-1 step.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem not_mem_tail {a : Sym} {l : List Sym} (h : a ∉ l) : a ∉ l.tail := by
  intro hm
  cases l with
  | nil => simp at hm
  | cons x xs =>
    simp at hm
    exact h (by simp [hm])

private def Qright (c : Config) : Prop :=
  s0 ∉ c.right.tail ∧
  (c.state = A → s0 ∉ c.right) ∧
  (c.state = B → s0 ∉ c.right) ∧
  (c.state = C → c.head = s1 → s0 ∉ c.right)

private theorem qright_all (hshort : Targets.CRunsShort) :
    ∀ c, Reachable c → Qright c := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [Qright, init]
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hd := ih d hk
      have hdshort : d.state = C → d.head = s1 → d.leftSym = s2 :=
        fun h1 h2 => hshort d ⟨k, hk⟩ h1 h2
      rcases d with ⟨q, l, x, r⟩
      cases q <;> cases x <;> cases l <;> cases r <;>
        simp [step, coyote, move, Qright] at hn hd hdshort ⊢ <;>
        subst hn <;> simp_all [Qright, Config.leftSym]
      all_goals first | exact not_mem_tail hd.1 | exact not_mem_tail hd

theorem BTwoRightNotZero : Targets.BTwoRightNotZero := by
  intro c hc hB h2 hr
  have hQ := qright_all CRunsShort c hc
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

end WilyCoyote.Solved