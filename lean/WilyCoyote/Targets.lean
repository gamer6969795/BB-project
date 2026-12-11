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

Before posting, every statement about the machine's run was tested on the real
machine up to 3 × 10⁹ steps (`tools/check_targets.c`), and the computational ones
against the reference run. The shift rules were checked on concrete tapes. The final
answers (Goal, CoyoteHalts, TwinGoal, Equivalence, RightEndGrowsForever) cannot be
tested by running the machine.
-/
namespace WilyCoyote
open Sym St

/-- `c` is reached from the blank tape. -/
def Reachable (c : Config) : Prop := ∃ n, run coyote n init = some c

/-! ## Definitions used by the targets -/

/-- One step that also tracks the head's cell number (the start cell is 0). -/
def stepP (cp : Config × Int) : Option (Config × Int) :=
  (coyote cp.1.state cp.1.head).map fun r =>
    (move cp.1 r.write r.dir r.next, match r.dir with | .L => cp.2 - 1 | .R => cp.2 + 1)

/-- `n` steps with the head position tracked. -/
def runP : Nat → Config × Int → Option (Config × Int)
  | 0, x => some x
  | n + 1, x => (stepP x).bind (runP n)

/-- After `n` steps from the blank tape the machine is in configuration `c`
with the head on cell `p`. -/
def At (n : Nat) (c : Config) (p : Int) : Prop := runP n (init, 0) = some (c, p)

/-- Number of visited cells. -/
def Config.width (c : Config) : Nat := c.left.length + 1 + c.right.length

/-- Cell number of the rightmost visited cell, when the head is on cell `p`. -/
def Config.hiCell (c : Config) (p : Int) : Int := p + c.right.length

/-- `(2 1)ᵏ` as a list, nearest cell first. -/
def twoOne : Nat → List Sym
  | 0 => []
  | k + 1 => s2 :: s1 :: twoOne k

/-- `(1 2)ᵏ` as a list, nearest cell first. -/
def oneTwo : Nat → List Sym
  | 0 => []
  | k + 1 => s1 :: s2 :: oneTwo k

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

/-- Task WC-076. The Coyote side is exactly alternating: every visited cell left of
the head and at or left of the start cell reads 1, 2, 1, 2, … counting from the
leftmost cell. (Index `i` counts cells left of the head, nearest first; that cell is
number `p - 1 - i`, and the `len - 1 - i`-th from the left end.) -/
def LeftRegionAlternates : Prop :=
  ∀ n c p, At n c p → ∀ i : Nat, i < c.left.length → p - 1 - i ≤ 0 →
    c.left.getD i s0 = if (c.left.length - 1 - i) % 2 = 0 then s1 else s2

/-- Task WC-077. Shift rule, walking right: from C reading 1 with 2,1 to its left,
the machine crosses `(2 1)ᵏ` in exactly 4k steps and leaves the tape unchanged. -/
def ShiftWalkRight : Prop :=
  ∀ (k : Nat) (l r : List Sym),
    run coyote (4 * k) ⟨C, s2 :: s1 :: l, s1, twoOne k ++ r⟩ =
      some ⟨C, twoOne (k + 1) ++ l, s1, r⟩

/-- Task WC-078. Shift rule, sweeping left: state A crosses `(2 1)ᵏ` or `(1 2)ᵏ`
leftward in exactly 2k steps, swapping every 1 and 2 it passes. -/
def ShiftSweepLeft : Prop :=
  ∀ (k : Nat) (l r : List Sym),
    run coyote (2 * k) ⟨A, twoOne k ++ l, s1, r⟩ = some ⟨A, l, s1, oneTwo k ++ r⟩ ∧
    run coyote (2 * k) ⟨A, oneTwo k ++ l, s2, r⟩ = some ⟨A, l, s2, twoOne k ++ r⟩

/-- Task WC-079. Lower half of the square-root law: after `n` steps at least
√(2n/3) cells have been visited. -/
def WidthLowerBound : Prop :=
  ∀ n c, run coyote n init = some c → 2 * n ≤ 3 * c.width ^ 2

/-- Task WC-080. Upper half of the square-root law: after `n` steps at most
√(2n + 39) cells have been visited. -/
def WidthUpperBound : Prop :=
  ∀ n c, run coyote n init = some c → c.width ^ 2 ≤ 2 * n + 39

/-- Task WC-081. The Roadrunner grows at most logarithmically: after `n ≥ 1` steps
the rightmost visited cell is at most `2 log₂ n + 1`. -/
def RightEndLogUpper : Prop :=
  ∀ n c p, At n c p → 1 ≤ n → c.hiCell p ≤ 2 * (Nat.log2 n : Int) + 1

/-- Task WC-082. The Roadrunner keeps growing: after `n ≥ 2` steps the rightmost
visited cell is at least `log₂ n - 1`. -/
def RightEndLogLower : Prop :=
  ∀ n c p, At n c p → 2 ≤ n → (Nat.log2 n : Int) ≤ c.hiCell p + 1

/-- Task WC-083. The right end of the tape grows without bound. -/
def RightEndGrowsForever : Prop :=
  ∀ N : Nat, ∃ n c p, At n c p ∧ (N : Int) ≤ c.hiCell p

/-- Task WC-084. No halt in the first 10¹⁰ steps (matches the reference run). -/
def RunsTenBillion : Prop := (run coyote 10000000000 init).isSome = true

/-- Task WC-085. The exact configuration after 10⁶ steps, matching the reference
run (`data/reference/checkpoints.txt`, t = 1000000: state C, head on cell -752,
visited cells -812 to 29). -/
def ConfigMillion : Prop :=
  run coyote 1000000 init = some ⟨C, [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1],
    s1,
    [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s1, s1, s2, s2, s2, s2, s1, s1, s2, s2, s1, s1, s2, s2, s1, s2, s2, s1, s2, s2, s1, s2, s2, s1, s2, s2, s1, s1, s1]⟩

end Targets
end WilyCoyote
