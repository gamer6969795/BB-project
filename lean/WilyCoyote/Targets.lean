import WilyCoyote.Machine
import WilyCoyote.Statement
/-!
# Proof targets

Each `Prop` below is a fixed, exact statement. A proof of one is accepted
**automatically**: put a theorem named `WilyCoyote.Solved.<Target>` with exactly the
type `WilyCoyote.Targets.<Target>` in a file `lean/WilyCoyote/Proofs/<Target>.lean`.
CI checks the type, the axioms, and that nothing else changed; the matching tasks are
then marked checked on the board without waiting for a human.

This file is hash-guarded (see `lean/guard.sha256`). Changing a target is a
deliberate maintainer decision, never part of a proof.

Every target here except the final answers (Goal, CoyoteHalts, TwinGoal,
Equivalence) was tested on the real machine at every step up to 3 × 10⁹ before
being posted (`tools/check_targets.c`).
-/
namespace WilyCoyote
open Sym St

/-- `c` is reached from the blank tape. -/
def Reachable (c : Config) : Prop := ∃ n, run coyote n init = some c

namespace Targets

/-- Task WC-034. Whenever state C reads a 1, the cell to its left is a 2.
So C writes 0, steps left onto that 2 and leaves C at once: a visit to C lasts at
most 2 steps, and C can never walk left over a run of 1s. -/
def CRunsShort : Prop :=
  ∀ c, Reachable c → c.state = C → c.head = s1 → c.leftSym = s2

/-- Task WC-040. Apart from the cell under the head, at most one visited
cell holds a 0, and that cell is at most 2 cells from the head. (Lists hold every
visited cell; the head's neighbours are index 0, the next cells index 1.) -/
def NoInteriorZero : Prop :=
  ∀ c, Reachable c →
    (c.left ++ c.right).count s0 ≤ 1 ∧
    (∀ x ∈ c.left.drop 2, x ≠ s0) ∧
    (∀ x ∈ c.right.drop 2, x ≠ s0)

/-- Task WC-063. The machine can only ever reach "state C reading 0" (its
halting situation) from state B reading a 2 on the rightmost visited cell. -/
def HaltOnlyAtRightEnd : Prop :=
  ∀ c c', Reachable c → step coyote c = some c' → c'.state = C → c'.head = s0 →
    c.state = B ∧ c.head = s2 ∧ c.right = []

/-- Task WC-010. No halt in the first 10⁸ steps. Far beyond what the kernel can
check step by step (10⁴ steps take about 4 s), so this needs a verified
accelerated simulator. -/
def RunsHundredMillion : Prop := (run coyote 100000000 init).isSome = true

/-- Task WC-006. The equivalence of holdouts #531 and #532. -/
def Equivalence : Prop := WilyCoyote.Equivalence

/-- Task WC-069. The main goal: Wily Coyote never halts. -/
def Goal : Prop := WilyCoyote.Goal

/-- Task WC-070. The twin, holdout #532, never halts. -/
def TwinGoal : Prop := WilyCoyote.TwinGoal

/-- Task WC-071. The other possible answer: Wily Coyote does halt. Exactly one of
`Goal` and `CoyoteHalts` is true, so whichever way the problem resolves, the proof is
accepted automatically. -/
def CoyoteHalts : Prop := Halts coyote

/-- Task WC-072. In state B, the cell to the left of the head is a 1. -/
def BLeftIsOne : Prop :=
  ∀ c, Reachable c → c.state = B → c.leftSym = s1

/-- Task WC-073. Only state A ever stands on the leftmost visited cell. So B and C
never reach the left end, and the left end can never cause a halt. -/
def OnlyAAtLeftEnd : Prop :=
  ∀ c, Reachable c → c.left = [] → c.state = A

/-- Task WC-074. The leftmost visited cell is never a 2 (it is the head's own cell
when the head stands there). -/
def LeftEndNeverTwo : Prop :=
  ∀ c, Reachable c → c.left.getLast?.getD c.head ≠ s2

/-- Task WC-075. Whenever state C reads a 1, the two cells to its left are a 2 (the
nearer) and then a 1. A stronger form of `CRunsShort`, which may be easier to prove
by induction. -/
def CReadsOneContext : Prop :=
  ∀ c, Reachable c → c.state = C → c.head = s1 → c.left.take 2 = [s2, s1]

end Targets
end WilyCoyote
