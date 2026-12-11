import WilyCoyote.Targets
import WilyCoyote.Basic
/-!
# Proved lemmas for contributors

Small facts that used to be board targets. They are proved here so any proof can
use them: `import WilyCoyote.Lemmas`.
-/
namespace WilyCoyote
open Sym St

/-- The only ways into state C: from B reading 2, or from C reading 1. -/
theorem enterC (c c' : Config) (h : step coyote c = some c') (hC : c'.state = C) :
    (c.state = B ∧ c.head = s2) ∨ (c.state = C ∧ c.head = s1) := by
  rcases c with ⟨q, l, x, r⟩
  cases q <;> cases x <;> cases l <;> cases r <;> simp [step, coyote, move] at h <;>
    subst h <;> simp_all

/-- From B reading 2 with a 1 to its left, the next step is in C with 2, 1 to its left. -/
theorem enterC_fromB (c c' : Config) (h : step coyote c = some c') (hB : c.state = B)
    (h2 : c.head = s2) (hl : c.leftSym = s1) :
    c'.state = C ∧ c'.left.take 2 = [s2, s1] := by
  rcases c with ⟨q, l, x, r⟩
  simp only at hB h2
  subst hB h2
  cases l with
  | nil => simp [Config.leftSym] at hl
  | cons y l =>
    simp [Config.leftSym] at hl
    subst hl
    cases r <;> simp [step, coyote, move] at h <;> subst h <;> simp

/-- One step from C reading 1 with 2, 1 to its left: C then reads the 2. -/
theorem cStep_fromOne (l r : List Sym) :
    step coyote ⟨C, s2 :: s1 :: l, s1, r⟩ = some ⟨C, s1 :: l, s2, s0 :: r⟩ := rfl

/-- One 4-step cycle of the rightward walk: the case k = 1 of `ShiftWalkRight`. -/
theorem walk_one_cycle (l r : List Sym) :
    run coyote 4 ⟨C, s2 :: s1 :: l, s1, s2 :: s1 :: r⟩ =
      some ⟨C, s2 :: s1 :: s2 :: s1 :: l, s1, r⟩ := rfl

/-- One 2-step piece of the leftward sweep: the case k = 1 of `ShiftSweepLeft`. -/
theorem sweep_one_cell (l r : List Sym) :
    run coyote 2 ⟨A, s2 :: s1 :: l, s1, r⟩ = some ⟨A, l, s1, s1 :: s2 :: r⟩ ∧
    run coyote 2 ⟨A, s1 :: s2 :: l, s2, r⟩ = some ⟨A, l, s2, s2 :: s1 :: r⟩ :=
  ⟨rfl, rfl⟩

/-- The strong form of the C lemma gives the short form. -/
theorem cRunsShort_of_context (h : Targets.CReadsOneContext) : Targets.CRunsShort := by
  intro c hc hC h1
  have := h c hc hC h1
  rcases c with ⟨q, l, x, r⟩
  simp only at this ⊢
  match l, this with
  | a :: b :: _, h' => simp at h'; simp [Config.leftSym, h'.1]

/-- The main goal and the equivalence settle the twin, holdout #532. -/
theorem twinGoal_of_goal_equiv (g : Goal) (e : Equivalence) : TwinGoal :=
  fun h => g (e.mpr h)

end WilyCoyote
