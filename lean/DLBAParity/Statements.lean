import DLBAParityCore
import DLBAParity.VarLen

/-!
# The agreed statements (DLBA parity project)

Fixed `Prop` definitions, NOT theorems with `sorry`: the library always builds
cleanly. A proof has exactly the type of a target in `DLBAParity.Targets`.

The object of study is the canonical busy beaver (`DLBAParityCore.BB` in Lean),
written `BB_DLBA` in the conjecture. `BB_DLBA(3,2) = 81` is the exact anchor.

The MAIN goal is ONE fixed-state DLBA whose tape length is free. State count
`q` is fixed; each input `n` is written on `n+2` work cells, so a single machine
must work for every tape length. It halts exactly when `BB_DLBA(n,2)` is ODD,
for every `n` — whether the parity is constant or not. A family of machines
(one per `n`, or chosen by a code function) is explicitly not the goal.

`ConstantOne` is only a sufficient route, not an assumed fact.

Targets use `abbrev`: with a `def`, the kernel unfolds the
noncomputable BB term while checking proof types (deep recursion / RSS cap in
Lean 4.33.1).
-/
namespace DLBAParity

/-- Canonical BB_DLBA parity at m = 2: `BB_DLBA(n,2) % 2`. -/
noncomputable abbrev bbParity (n : Nat) : Nat := DLBAParityCore.BB n 2 % 2

/-- A Boolean function is DLBA-computable when ONE fixed-state variable-tape
DLBA halts on the unary input `n` exactly when `f n = true`. -/
def DLBAComputableBool (f : Nat → Bool) : Prop :=
  ∃ (q : Nat) (hq : 0 < q) (M : VarLen.VarDLBA q 2),
    ∀ n, VarLen.halts M (VarLen.input q n hq) ↔ f n = true

/-- MAIN: a single variable-tape DLBA decides oddness of BB_DLBA(n,2) for
 * every n, on unary input of length n (n+2 work cells). -/
def SingleMachineParityHalting : Prop :=
  ∃ (q : Nat) (hq : 0 < q), ∃ M : VarLen.VarDLBA q 2,
    ∀ n, VarLen.halts M (VarLen.input q n hq) ↔ DLBAParityCore.BB n 2 % 2 = 1

/-- Dual main: a single fixed-state variable-tape DLBA halts iff BB parity is even. -/
def UniformEvenParityHalting : Prop :=
  ∃ (q : Nat) (hq : 0 < q), ∃ M : VarLen.VarDLBA q 2,
    ∀ n, VarLen.halts M (VarLen.input q n hq) ↔ DLBAParityCore.BB n 2 % 2 = 0

/-- A sufficient route, NOT assumed: parity is constantly odd. -/
def ConstantOne : Prop := ∀ n, bbParity n = 1

/-- A weaker sufficient route: parity is eventually constant, either way. -/
def EventuallyConstantParity : Prop :=
  ∃ N b, b < 2 ∧ ∀ n ≥ N, bbParity n = b

end DLBAParity
