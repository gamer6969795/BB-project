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

/-- In state B, the cell to the left of the head is always a 1: the only way into B
is A reading 0, which writes a 1 and moves right. -/
theorem bLeftIsOne (c : Config) (hc : Reachable c) (hB : c.state = B) : c.leftSym = s1 := by
  obtain ⟨n, hn⟩ := hc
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

/-- A C-visit in three steps: C reading 2 on cell 1 with a nonzero cell after it
steps right, swaps that cell (1 ↔ 2), writes 1 on cell 1 and leaves to cell 0 in A. -/
theorem cVisit (x : Sym) (l : List Sym) (b : Sym) (r : List Sym) (hb : b ≠ s0) :
    run coyote 3 ⟨C, x :: l, s2, b :: r⟩ =
      some ⟨A, l, x, s1 :: (if b = s1 then s2 else s1) :: r⟩ := by
  cases b
  · exact absurd rfl hb
  · rfl
  · rfl

/-- Two killing tails: no word ending in 2 2 or in 2 1 1 is dangerous. -/
theorem killingTails : Kills [s2, s2] ∧ Kills [s2, s1, s1] := by
  constructor <;> intro u <;> unfold Dangerous dangerRun <;> rw [List.foldl_append] <;>
    generalize List.foldl dangerStep 0 u = n <;> rcases n with _ | _ | _ | n <;> simp [dangerStep]

/-- Deep ticks staying safe gives `CounterSafe`: the start word 1 2 2 is not dangerous,
and every other tick keeps a killing tail. -/
theorem counterSafe_of_deep (h : Targets.DeepTicksSafe) : Targets.CounterSafe := by
  intro w hw
  cases hw with
  | start => unfold Dangerous; decide
  | tick hcw htick =>
    rename_i w0
    by_cases hd : ∀ s u, Kills s → w0 = u ++ s → ∀ u', w ≠ u' ++ s
    · exact h w0 w hcw htick hd
    · exact fun hdang => hd (fun s u hk _ u' hw' => by subst hw'; exact hk u' hdang)

end WilyCoyote
