import WilyCoyote.Targets
import WilyCoyote.Basic
/-!
# Proof of `BLeftIsOne`

The only transition into state B is A reading 0, which writes a 1 and moves right,
so the cell left of a B-head is always that freshly written 1.
-/
namespace WilyCoyote.Solved
open WilyCoyote Sym St

/-- Any step that lands in state B leaves a 1 just left of the head. -/
theorem step_into_B_leftSym (c c' : Config) (h : step coyote c = some c')
    (hB : c'.state = B) : c'.leftSym = s1 := by
  rcases c with ⟨q, l, x, r⟩
  cases q <;> cases x <;> cases r <;> cases l <;> simp [step, coyote, move] at h <;>
    subst h <;> simp_all [Config.leftSym]

/-- Running `n + 1` steps is running `n` steps and then one more. -/
theorem run_succ_last (n : Nat) (c : Config) :
    run coyote (n + 1) c = (run coyote n c).bind (step coyote) := by
  rw [run_add]
  cases run coyote n c with
  | none => rfl
  | some d =>
    simp only [Option.bind_some, run]
    cases step coyote d <;> rfl

theorem BLeftIsOne : Targets.BLeftIsOne := by
  intro c ⟨n, hn⟩ hB
  cases n with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst hn
    simp [init] at hB
  | succ k =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      exact step_into_B_leftSym d c hn hB

end WilyCoyote.Solved
