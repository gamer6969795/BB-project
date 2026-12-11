import WilyCoyote.Machine
/-!
# First proved facts

Small, fully checked lemmas that later proofs build on.
-/
namespace WilyCoyote
open Sym St

/-- The only way to halt in one step: state C reading 0. -/
theorem step_coyote_none_iff (c : Config) :
    step coyote c = none ↔ c.state = C ∧ c.head = s0 := by
  rcases c with ⟨q, l, h, r⟩
  cases q <;> cases h <;> simp [step, coyote]

/-- Same for the twin. -/
theorem step_twin_none_iff (c : Config) :
    step twin c = none ↔ c.state = C ∧ c.head = s0 := by
  rcases c with ⟨q, l, h, r⟩
  cases q <;> cases h <;> simp [step, twin]

/-- Running splits: `n + m` steps are `n` steps then `m` steps. -/
theorem run_add (M : Table) (n m : Nat) (c : Config) :
    run M (n + m) c = (run M n c).bind (run M m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.add_right_comm, run, run]
    cases h : step M c with
    | none => simp
    | some c' => simp [ih]

/-- Once halted, a machine stays halted for any longer run. -/
theorem run_none_mono (M : Table) {n m : Nat} (h : n ≤ m) (c : Config)
    (hn : run M n c = none) : run M m c = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add, hn]; rfl

/-- The two machines differ only in the transition for (C, 1). -/
theorem coyote_eq_twin_off_C1 (q : St) (s : Sym) (h : ¬ (q = C ∧ s = s1)) :
    coyote q s = twin q s := by
  cases q <;> cases s <;> simp_all [coyote, twin]

end WilyCoyote

namespace WilyCoyote
open Sym St

/-- The cell just left of the head (0 if unvisited). -/
def Config.leftSym (c : Config) : Sym := c.left.headD s0
/-- The cell just right of the head (0 if unvisited). -/
def Config.rightSym (c : Config) : Sym := c.right.headD s0

/-- One step before a halt (task WC-063, first step): the machine reaches
"state C reading 0" only from B reading 2 with a 0 to its right, or from
C reading 1 with a 0 to its left. -/
theorem pre_halt (c c' : Config) (h : step coyote c = some c')
    (hs : c'.state = C) (hh : c'.head = s0) :
    (c.state = B ∧ c.head = s2 ∧ c.rightSym = s0) ∨
    (c.state = C ∧ c.head = s1 ∧ c.leftSym = s0) := by
  rcases c with ⟨q, l, x, r⟩
  rcases c' with ⟨q', l', x', r'⟩
  simp only at hs hh
  subst hs hh
  cases q <;> cases x <;> cases l <;> cases r <;>
    simp_all [step, coyote, move, Config.leftSym, Config.rightSym]

end WilyCoyote
