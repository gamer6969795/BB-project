import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Targets

/-!
# Right-side zero locations along the Coyote orbit

A step-local invariant: no zero occurs at index >= 1 of the right list, and a
zero at its head occurs only in state C reading a 2. Combined with the
already-proved `CRunsShort`, this is the key ingredient for entry-word
zero-freeness (WC-107).

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
Based on the BBChallenge community decomposition (https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/


namespace WilyCoyote.Solved
open Sym St

def RightZeroOK (c : Config) : Prop :=
  (∀ j, 1 ≤ j → j < c.right.length → c.right.getD j s0 ≠ s0) ∧
  (c.right.head? = some s0 → c.state = C ∧ c.head = s2)

private theorem cons_zero_free (x : Sym) (l : List Sym)
    (h : ∀ j, 1 ≤ j → j < (x :: l).length → (x :: l).getD j s0 ≠ s0) :
    (∀ j, 1 ≤ j → j < l.length → l.getD j s0 ≠ s0) ∧ l.head? ≠ some s0 := by
  cases l with
  | nil => simp
  | cons y ys =>
      constructor
      · intro j hj hjlt
        have hj' : j + 1 < (x :: y :: ys).length := by
          simp
          omega
        have h' := h (j + 1) (by omega) hj'
        simpa using h'
      · have h' := h 1 (by omega) (by simp)
        simpa using h'

private theorem cons_tail_zero (x : Sym) (l : List Sym)
    (hz : (∀ j, 1 ≤ j → j < l.length → l.getD j s0 ≠ s0) ∧ l.head? ≠ some s0) :
    ∀ j, 1 ≤ j → j < (x :: l).length → (x :: l).getD j s0 ≠ s0 := by
  intro j hj hjlt
  cases l with
  | nil =>
      simp at hjlt
      omega
  | cons y ys =>
      cases j with
      | zero => omega
      | succ j =>
          cases j with
          | zero =>
              simp at hz ⊢
              exact hz.2
          | succ j =>
              simp at hjlt
              have h' := hz.1 (j + 1) (by omega) (by simpa using hjlt)
              simpa using h' 

private theorem prepend_zero_free (x y : Sym) (ys : List Sym)
    (hz : ∀ j, 1 ≤ j → j < (y :: ys).length → (y :: ys).getD j s0 ≠ s0)
    (hy : y ≠ s0) :
    ∀ j, 1 ≤ j → j < (x :: y :: ys).length → (x :: y :: ys).getD j s0 ≠ s0 := by
  intro j hj hjlt
  cases j with
  | zero => omega
  | succ j =>
      cases j with
      | zero => simpa using hy
      | succ j =>
          simp at hjlt
          have h' := hz (j + 1) (by omega) (by simpa using hjlt)
          simpa using h'

theorem rightZero_step (hshort : Targets.CRunsShort) (c c' : Config) (n : Nat)
    (hreach : run coyote n init = some c) (h : step coyote c = some c')
    (hc : RightZeroOK c) : RightZeroOK c' := by
  unfold Targets.CRunsShort at hshort
  have hs2all : c.state = C → c.head = s1 → c.leftSym = s2 := by
    intro hs hx
    exact hshort c ⟨n, hreach⟩ hs hx
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases r with
  | nil =>
      cases s <;> cases x <;> cases l <;>
        simp [step, coyote, move, RightZeroOK] at h ⊢
      all_goals
        rcases h with ⟨hs, hl, hx, hr⟩
        subst s'
        subst l'
        subst x'
        subst r'
        simp_all
      all_goals
        have hs2 := hs2all
        simp [Config.leftSym, List.headD] at hs2
      all_goals
        constructor
        · intro j hj
          omega
        · assumption
  | cons y ys =>
      cases s <;> cases x <;> cases l <;>
        simp [step, coyote, move, RightZeroOK] at h hc ⊢
      all_goals
        rcases h with ⟨hs, hl, hx, hr⟩
        subst s'
        subst l'
        subst x'
        subst r'
        simp_all
      all_goals
        have hz : ∀ j, 1 ≤ j → j < (y :: ys).length → (y :: ys).getD j s0 ≠ s0 := by
          intro j hj hjlt
          first
          | (have hx := hc.1 j hj hjlt
             rw [List.getElem_eq_getD s0] at hx
             exact hx)
          | (have hx := hc j hj hjlt
             rw [List.getElem_eq_getD s0] at hx
             exact hx)
          | (have hx := hc.1 j hj hjlt
             simpa [List.getD] using hx)
        have hz' := cons_zero_free y ys hz
        simp at hz'
        try
          (have hzconv : (∀ j, 1 ≤ j → j < ys.length → ys.getD j s0 ≠ s0) ∧
              ys.head? ≠ some s0 := by
             constructor
             · intro j hj hjlt
               have hx := hz'.1 j hj hjlt
               simpa [List.getD] using hx
             · simpa using hz'.2
           first
           | (cases hs2all; done)
           | (constructor
              · intro j hj hjlt
                rw [List.getElem_eq_getD s0]
                have hpair : (∀ j, 1 ≤ j → j < (y :: ys).length → (y :: ys).getD j s0 ≠ s0) ∧
                    (y :: ys).head? ≠ some s0 :=
                  ⟨cons_tail_zero y ys hzconv, by simpa using hc.2⟩
                exact cons_tail_zero s0 (y :: ys) hpair j hj hjlt
              · simpa [Config.leftSym, List.headD] using hs2all)
           | (intro j hj hjlt
              rw [List.getElem_eq_getD s0]
              have hpair : (∀ j, 1 ≤ j → j < (y :: ys).length → (y :: ys).getD j s0 ≠ s0) ∧
                  (y :: ys).head? ≠ some s0 :=
                ⟨cons_tail_zero y ys hzconv, by
                   first | simpa using hc.2 | simp⟩
              exact cons_tail_zero _ (y :: ys) hpair j hj hjlt)
           | (constructor
              · intro j hj hjlt
                first
                | exact hzconv.1 j hj hjlt
                | (rw [List.getElem_eq_getD s0]; exact hzconv.1 j hj hjlt)
              · intro hh
                first
                | exact hzconv.2 hh
                | (exfalso; exact hzconv.2 hh)
                | simpa using hzconv.2))

theorem rightZero_reachable (hshort : Targets.CRunsShort) :
    ∀ n c, run coyote n init = some c → RightZeroOK c := by
  intro n
  induction n with
  | zero =>
      intro c h
      simp [run] at h
      subst c
      simp [RightZeroOK, init]
  | succ k ih =>
      intro c h
      rw [run_succ_last] at h
      cases hk : run coyote k init with
      | none => simp [hk] at h
      | some d =>
          simp only [hk, Option.bind_some] at h
          exact rightZero_step hshort d c k hk h (ih d hk)

theorem runP_reachable : ∀ n (c d : Config) (p p' : Int),
    runP n (c, p) = some (d, p') → run coyote n c = some d := by
  intro n
  induction n with
  | zero =>
      intro c d p p' h
      simp [runP] at h
      rcases h with ⟨h1, h2⟩
      subst d
      rfl
  | succ k ih =>
      intro c d p p' h
      rw [runP_succ_last] at h
      rw [run_succ_last]
      cases hk : runP k (c, p) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨e, pe⟩
          simp only [hk, Option.bind_some] at h
          have hrun := ih c e p pe hk
          simp [hrun]
          have hs : step coyote e = some d := by
            cases hs : step coyote e with
            | none =>
                  simp [stepP, hs] at h
                  rcases h with ⟨a, ha, hm, hd⟩
                  rw [step, ha] at hs
                  cases hs
            | some r =>
                simp [stepP, hs] at h
                rcases h with ⟨a, ha, hm, hd⟩
                rw [step, ha] at hs
                injection hs with hsr
                exact congrArg some (hsr.symm.trans hm)
          rw [hs]
