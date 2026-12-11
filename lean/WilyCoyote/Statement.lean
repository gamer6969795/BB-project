import WilyCoyote.Machine
/-!
# The agreed statements

These are the theorems the project is trying to prove. They are stated as `Prop`
definitions (not theorems with `sorry`) so the library always builds cleanly.
A final proof must have exactly the type `WilyCoyote.Goal` (or `¬ WilyCoyote.Goal`
if the machine turns out to halt).

Plain English: starting from a blank tape in state A, Wily Coyote never reaches
its undefined transition (state C reading 0).
-/
namespace WilyCoyote

/-- Main goal (task WC-001): Wily Coyote never halts. -/
def Goal : Prop := ¬ Halts coyote

/-- Twin goal: holdout #532 never halts. -/
def TwinGoal : Prop := ¬ Halts twin

/-- The reported equivalence of #531 and #532 (task WC-006). -/
def Equivalence : Prop := Halts coyote ↔ Halts twin

end WilyCoyote
