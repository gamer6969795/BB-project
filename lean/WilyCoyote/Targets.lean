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
machine up to 3 × 10⁹ steps (`tools/check_targets.c`). The shift rules were checked on
concrete tapes. Small facts proved along the way live in `WilyCoyote/Lemmas.lean`. The final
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

/-- The danger automaton, read left to right over a word of the right region.
States 0, 1, 2; every other value is a dead state. A B-visit can only end with B
reading 2 on the last cell when the automaton ends in state 2 (see `BVisitDanger`). -/
def dangerStep : Nat → Sym → Nat
  | 0, .s1 => 1
  | 0, .s2 => 2
  | 1, .s1 => 2
  | 1, .s2 => 1
  | 2, .s1 => 0
  | _, _ => 3

/-- The danger automaton's final state on a word. -/
def dangerRun (w : List Sym) : Nat := w.foldl dangerStep 0

/-- `w` is accepted by the danger automaton. -/
def Dangerous (w : List Sym) : Prop := dangerRun w = 2

/-- Swap 1 and 2 (0 stays 0). -/
def flipSym : Sym → Sym
  | .s1 => .s2
  | .s2 => .s1
  | .s0 => .s0

/-- A B-visit run on its own. Start in state B on cell 1, the first cell of `w`, with
nothing to the left and blank cells to the right, and run until the head first steps
onto cell 0. `BVisit w w'` says this happens, leaving the word `w'` on cells 1, 2, … -/
def BVisit (w w' : List Sym) : Prop :=
  ∃ (k : Nat) (c : Config),
    runP k (⟨B, [], w.headD s0, w.tail⟩, 1) = some (c, 0) ∧
    (∀ j < k, ∀ d e, runP j (⟨B, [], w.headD s0, w.tail⟩, 1) = some (d, e) → 1 ≤ e) ∧
    c.right = w'

/-- The three-step C-visit as a function on words: cell 1 becomes 1, cell 2 is swapped.
(On the counter's words cell 1 is always a 2 here, see `cVisit` in Lemmas.lean.) -/
def cStep : List Sym → List Sym
  | _ :: b :: r => s1 :: flipSym b :: r
  | w => w

/-- `s` is a killing tail: no word ending in `s` is dangerous, whatever comes before. -/
def Kills (s : List Sym) : Prop := ∀ u, ¬ Dangerous (u ++ s)

/-- One tick of the Roadrunner counter: a B-visit, then the C-visit. -/
def Tick (w w' : List Sym) : Prop := ∃ v, BVisit w v ∧ w' = cStep v

/-- The words the counter passes through: start from 1 2 2 (the word at the B-visit
at step 17) and tick. -/
inductive Counter : List Sym → Prop
  | start : Counter [s1, s2, s2]
  | tick {w w' : List Sym} : Counter w → Tick w w' → Counter w'

/-! ### The B-visit as a scan

Run on its own, a B-visit to a word without 0s is a left-to-right scan that looks
back at most one cell. When the head first reaches cell `i + 1` (after the prefix
`u` of length `i`), its state and every cell it has passed are fixed functions of the
danger automaton. These definitions write that down. -/

/-- The machine state on first reaching a new cell, by danger-automaton state:
0 ↦ B, 1 ↦ A, 2 ↦ C, dead ↦ A. -/
def scanState : Nat → St
  | 0 => B
  | 2 => C
  | _ => A

/-- What a passed cell holds once the head has moved on: swapped in automaton state 1,
unchanged otherwise. -/
def scanMid : Nat → Sym → Sym
  | 1, x => flipSym x
  | _, x => x

/-- What the cell just behind the head holds on first reaching a new cell: a 0 after
the moves 0 –1→ 1 and 1 –2→ 1, otherwise as `scanMid`. -/
def scanLast : Nat → Sym → Sym
  | 0, .s1 => .s0
  | 1, .s2 => .s0
  | a, x => scanMid a x

/-- `scanMid` along a word, starting in automaton state `a`. -/
def scanMids : Nat → List Sym → List Sym
  | _, [] => []
  | a, y :: t => scanMid a y :: scanMids (dangerStep a y) t

/-- The cells 1, 2, … , `u.length` on first reaching cell `u.length + 1`. -/
def scanOut (u : List Sym) : List Sym :=
  match u.getLast? with
  | none => []
  | some y => scanMids 0 u.dropLast ++ [scanLast (dangerRun u.dropLast) y]

/-- The configuration on first reaching cell `u.length + 1` of the word `u ++ rest`
(the head is then on cell `u.length + 1`). -/
def scanCfg (u rest : List Sym) : Config :=
  ⟨scanState (dangerRun u), (scanOut u).reverse, rest.headD s0, rest.tail⟩

/-- The word a B-visit leaves behind, computed in one pass (automaton state `a`). When
the automaton dies, the head sweeps back to cell 0 swapping every cell; when the word
ends in state 0 or 1, the visit adds a short fixed ending. -/
def visitAux : Nat → List Sym → List Sym
  | _, [] => [s2]
  | a, y :: rest =>
    match dangerStep a y, rest with
    | 0, [] => [flipSym (scanLast a y), s2]
    | 1, [] => [s2, s1, s1, s2, s2]
    | 2, [] => []
    | 0, _ :: _ => flipSym (scanMid a y) :: visitAux 0 rest
    | 1, _ :: _ => flipSym (scanMid a y) :: visitAux 1 rest
    | 2, _ :: _ => flipSym (scanMid a y) :: visitAux 2 rest
    | _, [] => [flipSym (scanLast a y), s2, s2]
    | _, x :: t => flipSym (scanLast a y) :: flipSym x :: t

/-- The word left by a B-visit (for words that are not dangerous). -/
def visitWord (w : List Sym) : List Sym := visitAux 0 w

/-- One tick of the counter as a function: the B-visit, then the C-visit. -/
def tickWord (w : List Sym) : List Sym := cStep (visitWord w)

/-- The counter's words in order: 1 2 2, then `tickWord` applied `n` times. -/
def tickIter : Nat → List Sym
  | 0 => [s1, s2, s2]
  | n + 1 => tickWord (tickIter n)

/-- Run `k` steps from `(c, p)` with the head on cells ≥ 1 at every step up to `k`. -/
def StaysRight (k : Nat) (c : Config) (p : Int) : Prop :=
  ∀ j ≤ k, ∀ d e, runP j (c, p) = some (d, e) → 1 ≤ e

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


/-! ## Easier pieces of the harder targets

Smaller invariants, and "bridges" that combine other targets.
A bridge is a target of the form `A → B → C`: proving it shows the harder target
`C` follows from the smaller ones, so the hard work is isolated. Proof files may
import other proofs from `WilyCoyote.Proofs`. -/





/-- Task WC-090. State C never stands on the leftmost visited cell. -/
def CNeverAtLeftEnd : Prop :=
  ∀ c, Reachable c → c.state = C → c.left ≠ []

/-- Task WC-091. Bridge: with C kept off the left end (and `bLeftIsOne` in
Lemmas.lean), only A reaches the left end. -/
def OnlyAFromCNeverLeft : Prop := CNeverAtLeftEnd → OnlyAAtLeftEnd

/-- Task WC-092. Bridge: if only A visits the left end, the leftmost cell is never 2. -/
def LeftEndFromOnlyA : Prop := OnlyAAtLeftEnd → LeftEndNeverTwo

/-- Task WC-093. When B reads a 2 somewhere other than the right end, the cell to its
right is not 0. -/
def BTwoRightNotZero : Prop :=
  ∀ c, Reachable c → c.state = B → c.head = s2 → c.right ≠ [] → c.rightSym ≠ s0

/-- Task WC-094. Bridge to the halting characterization (use `pre_halt` in Basic.lean). -/
def HaltFromParts : Prop := CRunsShort → BTwoRightNotZero → HaltOnlyAtRightEnd

/-- Task WC-095. The heart of the problem: B never reads a 2 on the rightmost cell. -/
def NeverBTwoAtRightEnd : Prop :=
  ∀ c, Reachable c → c.state = B → c.right = [] → c.head ≠ s2

/-- Task WC-096. Bridge: the halting characterization plus the heart of the problem
give the main goal. -/
def GoalFromParts : Prop := HaltOnlyAtRightEnd → NeverBTwoAtRightEnd → Goal


/-- Task WC-098. One direction of the equivalence: if #531 halts, so does #532. -/
def EquivalenceForward : Prop := Halts coyote → Halts twin

/-- Task WC-099. The other direction: if #532 halts, so does #531. -/
def EquivalenceBackward : Prop := Halts twin → Halts coyote

/-- Task WC-100. Bridge: if the machine never halts, the logarithmic lower bound
makes the right end grow forever. -/
def GrowsFromParts : Prop := Goal → RightEndLogLower → RightEndGrowsForever





/-! ## The heart of the problem, split up

The cells right of the start cell hold the "Roadrunner" counter. The head visits
them in strict alternation: a B-visit (enter in state B), then a C-visit (enter
in state C, three steps, swap the first two cells), and so on. Only a B-visit can
put B on a 2 at the right end, and run on its own a B-visit does that exactly for
the words a 4-state automaton accepts (`Dangerous`). So `NeverBTwoAtRightEnd`
splits into: the frame lemma, the automaton fact, two shape facts about entries,
the core (`OrbitAvoidsDanger`), and a bridge. An entry is a step from cell 0 to
cell 1. -/

/-- Task WC-105. Frame lemma: a run that never moves left of its starting cell
behaves the same whatever lies to its left. -/
def RunFrame : Prop :=
  ∀ (k : Nat) (q : St) (x : Sym) (r l : List Sym) (c : Config) (p : Int),
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e) →
    runP k (⟨q, l, x, r⟩, 1) = some (⟨c.state, c.left ++ l, c.head, c.right⟩, p)

/-- Task WC-106. Run on its own, a B-visit to a word without 0s can only put B on
a 2 at the right end (before leaving to the left) if the word is `Dangerous`. -/
def BVisitDanger : Prop :=
  ∀ (x : Sym) (r : List Sym), (∀ y ∈ x :: r, y ≠ s0) →
    ∀ (k : Nat) (c : Config) (p : Int),
      runP k (⟨B, [], x, r⟩, 1) = some (c, p) →
      (∀ j ≤ k, ∀ d e, runP j (⟨B, [], x, r⟩, 1) = some (d, e) → 1 ≤ e) →
      c.state = B → c.right = [] → c.head = s2 → Dangerous (x :: r)

/-- Task WC-107. After the first step, every B-visit starts on a word with no 0s. -/
def EntryWordsZeroFree : Prop :=
  ∀ n c d, At n d 0 → At (n + 1) c 1 → c.state = B → 2 ≤ n + 1 →
    ∀ y ∈ c.head :: c.right, y ≠ s0

/-- Task WC-108. From step 6 on, every visit starts either in B, or in C reading a 2
with a nonzero cell after it (the harmless three-step C-visit, `cVisit` in Lemmas.lean). -/
def EntryShape : Prop :=
  ∀ n c d, At n d 0 → At (n + 1) c 1 → 6 ≤ n + 1 →
    c.state = B ∨ (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0)

/-- Task WC-109. The core: the counter never hands a B-visit a dangerous word. -/
def OrbitAvoidsDanger : Prop :=
  ∀ n c d, At n d 0 → At (n + 1) c 1 → c.state = B → ¬ Dangerous (c.head :: c.right)

/-- Task WC-110. Bridge: the five pieces give `NeverBTwoAtRightEnd`. -/
def NeverBTwoFromVisits : Prop :=
  RunFrame → BVisitDanger → EntryWordsZeroFree → EntryShape → OrbitAvoidsDanger →
    NeverBTwoAtRightEnd

/-! ## The counter, named

`Tick` and `Counter` (above) describe the right region on its own: words, no tape
positions, no time. These targets connect them to the machine and isolate the core
as a statement purely about words. -/

/-- Task WC-111. The machine follows the tick: from step 17 on, every B-visit starts
on a word of the counter. -/
def MachineFollowsTick : Prop :=
  ∀ n c d, At n d 0 → At (n + 1) c 1 → c.state = B → 17 ≤ n + 1 →
    Counter (c.head :: c.right)

/-- Task WC-112. The core, about words only: no word of the counter is dangerous. -/
def CounterSafe : Prop := ∀ w, Counter w → ¬ Dangerous w

/-- Task WC-113. Bridge: following the tick plus a safe counter give `OrbitAvoidsDanger`
(the only earlier B-visit, at step 1, is checked directly). -/
def OrbitFromCounter : Prop := MachineFollowsTick → CounterSafe → OrbitAvoidsDanger

/-- Task WC-114. A B-visit has only one possible result. -/
def BVisitDeterministic : Prop := ∀ w v v', BVisit w v → BVisit w v' → v = v'

/-- Task WC-115. The counter's words never contain a 0. -/
def CounterZeroFree : Prop := ∀ w, Counter w → ∀ y ∈ w, y ≠ s0

/-! ## Most ticks are safe automatically

The danger automaton reads the same backwards, so a word is settled by its right
end: words ending in 2 2 or 2 1 1 are never dangerous (`killingTails` in
Lemmas.lean). A tick only rewrites the
cells its B-visit reaches, so it usually keeps the word's killing tail. Only the
rare "deep" ticks, which rewrite every killing tail, need an argument: 22 of the
first 22,357 ticks. `counterSafe_of_deep` in Lemmas.lean reduces `CounterSafe`
to `DeepTicksSafe`. -/

/-- Task WC-116. The danger automaton reads the same backwards. -/
def DangerReverse : Prop := ∀ w, Dangerous w ↔ Dangerous w.reverse


/-- Task WC-117. Frame lemma on the right: a run that never stands on the last cell of
its word behaves the same whatever cells follow. -/
def RunFrameRight : Prop :=
  ∀ (k : Nat) (q : St) (x : Sym) (r t : List Sym) (c : Config) (p : Int),
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → e ≤ r.length) →
    runP k (⟨q, [], x, r ++ t⟩, 1) = some (⟨c.state, c.left, c.head, c.right ++ t⟩, p)

/-- Task WC-118. Deep ticks stay safe: if a tick of the counter keeps none of the
word's killing tails, the new word is still not dangerous. -/
def DeepTicksSafe : Prop :=
  ∀ w w', Counter w → Tick w w' →
    (∀ s u, Kills s → w = u ++ s → ∀ u', w' ≠ u' ++ s) → ¬ Dangerous w'


/-! ## The B-visit, solved step by step

A B-visit is a scan (see `scanCfg`): three one-cell step lemmas (one per automaton
state) give the configuration on reaching every cell; three exit lemmas finish the
visit. Together they compute the visit's result exactly (`visitWord`), which gives
`BVisitDanger` and turns the counter into iterating one function, `tickWord`. -/

/-- Task WC-119. One cell of the scan in automaton state 0 (state B on the new cell). -/
def ScanStep0 : Prop :=
  ∀ u y rest, (∀ z ∈ u ++ [y], z ≠ s0) → dangerRun u = 0 →
    ∃ k, runP k (scanCfg u (y :: rest), (u.length : Int) + 1) =
        some (scanCfg (u ++ [y]) rest, (u.length : Int) + 2) ∧
      StaysRight k (scanCfg u (y :: rest)) ((u.length : Int) + 1)

/-- Task WC-120. One cell of the scan in automaton state 1 (state A on the new cell). -/
def ScanStep1 : Prop :=
  ∀ u y rest, (∀ z ∈ u ++ [y], z ≠ s0) → dangerRun u = 1 →
    ∃ k, runP k (scanCfg u (y :: rest), (u.length : Int) + 1) =
        some (scanCfg (u ++ [y]) rest, (u.length : Int) + 2) ∧
      StaysRight k (scanCfg u (y :: rest)) ((u.length : Int) + 1)

/-- Task WC-121. One cell of the scan in automaton state 2 (state C on the new cell). -/
def ScanStep2 : Prop :=
  ∀ u y rest, (∀ z ∈ u ++ [y], z ≠ s0) → dangerRun u = 2 →
    ∃ k, runP k (scanCfg u (y :: rest), (u.length : Int) + 1) =
        some (scanCfg (u ++ [y]) rest, (u.length : Int) + 2) ∧
      StaysRight k (scanCfg u (y :: rest)) ((u.length : Int) + 1)

/-- Task WC-122. The scan reaches every cell: a B-visit to `u ++ rest` reaches
`scanCfg u rest` while the automaton is alive on `u` (or has only just died). -/
def ScanReach : Prop :=
  ∀ u rest, (∀ z ∈ u, z ≠ s0) → dangerRun u.dropLast ≤ 2 →
    ∃ k, runP k (⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩, 1) =
        some (scanCfg u rest, (u.length : Int) + 1) ∧
      StaysRight k ⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩ 1

/-- Task WC-123. Bridge: the three one-cell steps give `ScanReach` (induction on `u`). -/
def ScanReachFromSteps : Prop := ScanStep0 → ScanStep1 → ScanStep2 → ScanReach

/-- Task WC-124. Exit after the automaton dies: from the configuration where it has just
died, the head sweeps back to cell 0, leaving `visitWord (u ++ rest)`. -/
def ScanExitDead : Prop :=
  ∀ u rest, (∀ z ∈ u ++ rest, z ≠ s0) → dangerRun u.dropLast ≤ 2 → 2 < dangerRun u →
    ∃ k, runP k (scanCfg u rest, (u.length : Int) + 1) = some (⟨A, [], s0, visitWord (u ++ rest)⟩, 0) ∧
      ∀ j < k, ∀ d e, runP j (scanCfg u rest, (u.length : Int) + 1) = some (d, e) → 1 ≤ e

/-- Task WC-125. Exit at the end of a word that ends in automaton state 0. -/
def ScanExitEnd0 : Prop :=
  ∀ w, (∀ z ∈ w, z ≠ s0) → dangerRun w = 0 →
    ∃ k, runP k (scanCfg w [], (w.length : Int) + 1) = some (⟨A, [], s0, visitWord w⟩, 0) ∧
      ∀ j < k, ∀ d e, runP j (scanCfg w [], (w.length : Int) + 1) = some (d, e) → 1 ≤ e

/-- Task WC-126. Exit at the end of a word that ends in automaton state 1 (it takes
`w.length + 11` steps and adds four cells). -/
def ScanExitEnd1 : Prop :=
  ∀ w, (∀ z ∈ w, z ≠ s0) → dangerRun w = 1 →
    ∃ k, runP k (scanCfg w [], (w.length : Int) + 1) = some (⟨A, [], s0, visitWord w⟩, 0) ∧
      ∀ j < k, ∀ d e, runP j (scanCfg w [], (w.length : Int) + 1) = some (d, e) → 1 ≤ e

/-- Task WC-127. The B-visit, computed: on a word without 0s that is not dangerous, the
visit leaves exactly `visitWord w`. -/
def VisitWordCorrect : Prop :=
  ∀ w, (∀ z ∈ w, z ≠ s0) → ¬ Dangerous w → BVisit w (visitWord w)

/-- Task WC-128. Bridge: reaching every cell plus the three exits give
`VisitWordCorrect`. -/
def VisitWordFromScan : Prop :=
  ScanReach → ScanExitDead → ScanExitEnd0 → ScanExitEnd1 → VisitWordCorrect

/-- Task WC-129. A B-visit to a dangerous word without 0s never gets back to cell 0
(it reaches the end in state C on a blank cell, and halts). -/
def VisitDangerHalts : Prop :=
  ∀ w v, (∀ z ∈ w, z ≠ s0) → BVisit w v → ¬ Dangerous w

/-- Task WC-130. Bridge: the computed visit gives `BVisitDanger` (if B stood on a 2 at
the right end, the next step would halt on a blank cell, but the visit gets back). -/
def BVisitDangerFromVisitWord : Prop := VisitWordCorrect → BVisitDanger

/-- Task WC-131. The visit word of a word without 0s has no 0s. -/
def VisitWordZeroFree : Prop :=
  ∀ w, (∀ z ∈ w, z ≠ s0) → ∀ z ∈ visitWord w, z ≠ s0

/-- Task WC-132. For a word that starts with 1, the visit word starts with 2 and its
second cell is not 0 (so the C-visit that follows is the harmless three-step one). -/
def VisitWordShape : Prop :=
  ∀ t, (∀ z ∈ s1 :: t, z ≠ s0) → ¬ Dangerous (s1 :: t) →
    ∃ b r, visitWord (s1 :: t) = s2 :: b :: r ∧ b ≠ s0

/-- Task WC-133. The core, as one function: no iterate of `tickWord` from 1 2 2 is
dangerous. Purely about words; each single case is a finite computation. -/
def IteratesSafe : Prop := ∀ n, ¬ Dangerous (tickIter n)

/-- Task WC-134. Bridge: with the visit computed, `IteratesSafe` gives `CounterSafe`
(use `BVisitDeterministic` and `CounterZeroFree`). -/
def CounterSafeFromIterates : Prop := VisitWordCorrect → IteratesSafe → CounterSafe

/-! ## Between visits: the trip left

After every visit the head steps onto cell 0 in state A, sweeps left across the
alternating Coyote side (`ShiftSweepLeft`), steps off its left end and walks back
right in four-step cycles (`AWalkRight`). It re-enters cell 1 in C if cell 0 held a
1, and in B if it held a 2, and never touches cells ≥ 1 on the way. Entering writes
1 (for B) or 2 (for C) on cell 0, so B-visits and C-visits alternate. -/

/-- Task WC-135. Every step from cell 1 to cell 0 lands in state A. -/
def ExitInA : Prop :=
  ∀ n c d, At n d 1 → At (n + 1) c 0 → c.state = A

/-- Task WC-136. Walking right: state A on a 0 crosses `(2 1)ᵏ` in exactly 4k steps,
leaving `(1 2)ᵏ` behind it (written nearest first as `twoOne k`). -/
def AWalkRight : Prop :=
  ∀ (k : Nat) (l r : List Sym),
    run coyote (4 * k) ⟨A, l, s0, twoOne k ++ r⟩ = some ⟨A, twoOne k ++ l, s0, r⟩

/-- Task WC-137. The trip rule: after stepping onto cell 0 (from step 6 on), the head
stays on cells ≤ 0 until it steps back onto cell 1, leaves the cells ≥ 1 as they were,
and enters in C if cell 0 held a 1 and in B if it held a 2. -/
def TripRule : Prop :=
  ∀ n c d, At n d 1 → At (n + 1) c 0 → 6 ≤ n →
    ∃ m e c', n + 1 ≤ m ∧ At m e 0 ∧ At (m + 1) c' 1 ∧
      (∀ j f q, n + 1 ≤ j → j ≤ m → At j f q → q ≤ 0) ∧
      c'.head :: c'.right = c.right ∧
      ((c.head = s1 ∧ c'.state = C) ∨ (c.head = s2 ∧ c'.state = B))

/-- Task WC-138. A B-visit in the machine is the B-visit run on its own: if the head
enters cell 1 in B and next gets back to cell 0 after `m` more steps, the cells ≥ 1 are
then `v` with `BVisit (word at entry) v` (use `RunFrame`). -/
def MachineVisitIsBVisit : Prop :=
  ∀ n c d m e, At n d 0 → At (n + 1) c 1 → c.state = B → At (n + 1 + m) e 0 →
    (∀ j < m, ∀ f q, At (n + 1 + j) f q → 1 ≤ q) →
    BVisit (c.head :: c.right) e.right

/-- Task WC-139. Bridge: the trip rule and the computed visit give
`MachineFollowsTick` (with `cVisit` in Lemmas.lean for the C-visits). -/
def MachineFollowsTickFromParts : Prop :=
  TripRule → MachineVisitIsBVisit → VisitDangerHalts → VisitWordCorrect → VisitWordShape →
    MachineFollowsTick

/-- Task WC-140. Bridge: the same parts give `EntryShape` (steps before 17 by computation). -/
def EntryShapeFromParts : Prop :=
  TripRule → MachineVisitIsBVisit → VisitDangerHalts → VisitWordCorrect → VisitWordShape →
    EntryShape

end Targets
end WilyCoyote
