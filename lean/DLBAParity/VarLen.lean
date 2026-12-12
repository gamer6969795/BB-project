import DLBAParityCore

/-!
# Variable-tape-length DLBA semantics for the parity project

In the core model the number of work cells equals the number of states
(`Config n m`). Here those two numbers are separated:

- `q` = number of states (fixed for the whole machine),
- `k` = number of work cells (chosen per input, can grow without bound),
- `m` = number of work symbols.

A single `VarDLBA q m` therefore runs on tapes of any length `k`. The step and
halting rules mirror the canonical core; only the tape length is independent of
`q`. Endmarkers are permanent and the movement alphabet has left/right only.
-/
open Classical

namespace DLBAParity.VarLen

/-- A configuration with `q` states, `k` work cells and `m` work symbols. -/
structure VarConfig (q k m : Nat) where
  state : Fin q
  head : Fin (k + 2)
  tape : Fin k → Fin m
  deriving DecidableEq

/-- `VarConfig q k m` as a product, used for its `Fintype` instance and cardinality. -/
def configEquiv (q k m : Nat) :
    VarConfig q k m ≃ (Fin q × Fin (k + 2) × (Fin k → Fin m)) where
  toFun c := (c.state, c.head, c.tape)
  invFun p := { state := p.1, head := p.2.1, tape := p.2.2 }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance instFintypeConfig (q k m : Nat) : Fintype (VarConfig q k m) :=
  Fintype.ofEquiv _ (configEquiv q k m).symm

/-- Work-tape index of a head position, if the head is on a work cell. -/
def workIndex {k : Nat} (i : Fin (k + 2)) : Option (Fin k) :=
  if h : 1 ≤ i.val ∧ i.val ≤ k then
    some ⟨i.val - 1, by omega⟩
  else none

/-- Symbol under the head. -/
def read {q k m : Nat} (c : VarConfig q k m) : Cell (Fin m) :=
  match workIndex c.head with
  | some i => .work (c.tape i)
  | none => if c.head.val = 0 then .leftEnd else .rightEnd

/-- Head movement; off-tape moves are illegal. -/
def move {k : Nat} (i : Fin (k + 2)) (d : DLBAParityCore.Direction) : Option (Fin (k + 2)) :=
  match d with
  | .left => if h : 1 ≤ i.val then some ⟨i.val - 1, by omega⟩ else none
  | .right => if h : i.val ≤ k then some ⟨i.val + 1, by omega⟩ else none

/-- A machine with `q` states; the tape length is NOT part of its type. -/
structure VarDLBA (q m : Nat) where
  δ : Fin q → Cell (Fin m) → Option (Fin q × Cell (Fin m) × DLBAParityCore.Direction)

/-- One step, mirroring the core step relation with `k` in place of `q`. -/
def step {q k m : Nat} (M : VarDLBA q m) (c c' : VarConfig q k m) : Prop :=
  match M.δ c.state (read c) with
  | none => False
  | some (q', s', d) =>
      c'.state = q' ∧
      move c.head d = some c'.head ∧
      match read c with
      | .leftEnd => s' = .leftEnd ∧ c'.tape = c.tape
      | .rightEnd => s' = .rightEnd ∧ c'.tape = c.tape
      | .work _a => ∃ b, s' = .work b ∧
                        ∃ i, workIndex c.head = some i ∧
                              c'.tape = Function.update c.tape i b

/-- `step` is decidable. -/
instance stepDecidable {q k m : Nat} (M : VarDLBA q m) (c c' : VarConfig q k m) :
    Decidable (step M c c') := by
  unfold step
  generalize ho : M.δ c.state (read c) = o
  cases o with
  | none => infer_instance
  | some x =>
    rcases x with ⟨q', s', d⟩
    haveI : Decidable (match read c with
        | .leftEnd => s' = .leftEnd ∧ c'.tape = c.tape
        | .rightEnd => s' = .rightEnd ∧ c'.tape = c.tape
        | .work _a => ∃ b, s' = .work b ∧
                          ∃ i, workIndex c.head = some i ∧
                               c'.tape = Function.update c.tape i b) := by
      generalize hr : read c = rc
      cases rc <;> infer_instance
    infer_instance

/-- Halting is the absence of a successor. -/
def halts {q k m : Nat} (M : VarDLBA q m) (c : VarConfig q k m) : Prop :=
  ¬ ∃ c', step M c c'

/-- `halts` is decidable via the finite configuration space. -/
instance haltsDecidable {q k m : Nat} (M : VarDLBA q m) (c : VarConfig q k m) :
    Decidable (halts M c) :=
  show Decidable (¬ ∃ c', step M c c') from inferInstance

/-- `Run M c t c'`: the machine reaches `c'` from `c` in `t` steps. -/
inductive Run {q k m : Nat} (M : VarDLBA q m) : VarConfig q k m → Nat → VarConfig q k m → Prop
  | zero (c) : Run M c 0 c
  | succ {c c' c'' t} : step M c c' → Run M c' t c'' → Run M c (t + 1) c''

/-- `Runtime M c t c'`: the machine halts at `c'` after exactly `t` steps from `c`. -/
def Runtime {q k m : Nat} (M : VarDLBA q m) (c : VarConfig q k m) (t : Nat)
    (c' : VarConfig q k m) : Prop :=
  Run M c t c' ∧ halts M c'

/-- Unary input `n` on `n+2` work cells: state 0, head on the first cell,
 * `n` ones followed by blanks. Requires at least one state. -/
def input (q n : Nat) (hq : 0 < q) : VarConfig q (n + 2) 2 where
  state := ⟨0, hq⟩
  head := ⟨1, by omega⟩
  tape := fun i => if (i : Nat) < n then ⟨1, by omega⟩ else ⟨0, by omega⟩

end DLBAParity.VarLen
