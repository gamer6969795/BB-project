import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
/-!
# WC-098 `EquivalenceForward`

If Wily Coyote (#531) halts, so does the twin (#532).  The machines agree
except at C reading a 1; there Coyote makes two extra steps through an
intermediate configuration before both reach the same successor.  We carry an
explicit witness for the matching twin configuration, so no global invariant
beyond `CRunsShort` is needed.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/
namespace WilyCoyote.Solved
open Sym St

private def shape1 (c : Config) : Prop :=
  c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.right.head?.getD s0 = s0
private def shape2 (c : Config) : Prop :=
  c.state = A ∧ c.head = s0 ∧ c.left ≠ [] ∧ c.left.head?.getD s0 = s2
private def conv1 (c : Config) : Config :=
  ⟨B, s1 :: s2 :: c.left, c.right.tail.head?.getD s0, c.right.tail.tail⟩
private def conv2 (c : Config) : Config :=
  ⟨B, s1 :: c.left, c.right.head?.getD s0, c.right.tail⟩
private def Match (c d : Config) : Prop :=
  c = d ∨ (shape1 c ∧ d = conv1 c) ∨ (shape2 c ∧ d = conv2 c)

private theorem coyote_match : ∀ m c, run coyote m init = some c →
    ∃ n d, run twin n init = some d ∧ Match c d := by
  intro m
  induction m with
  | zero =>
      intro c h
      simp [run] at h ⊢
      subst c
      exact ⟨0, init, rfl, Or.inl rfl⟩
  | succ k ih =>
      intro c h
      rw [run_succ_last] at h
      cases hk : run coyote k init with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          obtain ⟨n, d, hd, hbd⟩ := ih b hk
          cases hs : step coyote b with
          | none => simp [hs] at h
          | some c' =>
              rw [hs] at h
              simp only [Option.some.injEq] at h
              subst c
              rcases hbd with heq | hS1 | hS2
              · subst d
                by_cases hcs : b.state = C ∧ b.head = s1
                · have hshort := CRunsShort b ⟨k, hk⟩ hcs.1 hcs.2
                  rcases b with ⟨q, l, x, r⟩
                  rcases hcs with ⟨rfl, rfl⟩
                  cases l with
                  | nil => simp [Config.leftSym] at hshort
                  | cons a as =>
                      cases a <;> simp [Config.leftSym] at hshort
                      -- a = s2
                      simp [step, coyote, move] at hs
                      subst c'
                      refine ⟨n + 1, conv1 ⟨C, as, s2, s0 :: r⟩, ?_, ?_⟩
                      · rw [run_add, hd]
                        cases r <;> simp [run, step, twin, move, conv1]
                      · simp [Match, shape1, conv1]
                · have hstep : step twin b = some c' := by
                    rcases b with ⟨q, l, x, r⟩
                    cases q <;> cases x
                    case C.s1 => simp at hcs
                    all_goals
                      simp [step, coyote, twin, move] at hs ⊢ <;> try assumption
                  refine ⟨n + 1, c', ?_, Or.inl rfl⟩
                  rw [run_add, hd]
                  simp [run, hstep]
              · rcases hS1 with ⟨h1, rfl⟩
                simp only [shape1] at h1
                rcases h1 with ⟨hq, hx, hrne, hr0⟩
                rcases b with ⟨q, l, x, r⟩
                simp at hq hx hrne hr0
                subst q
                subst x
                cases r with
                | nil => contradiction
                | cons a as =>
                    cases a <;> simp at hr0
                    simp [step, coyote, move] at hs
                    subst c'
                    refine ⟨n, conv1 ⟨C, l, s2, s0 :: as⟩, hd, ?_⟩
                    simp [Match, shape2, conv1, conv2]
              · rcases hS2 with ⟨h2, rfl⟩
                simp only [shape2] at h2
                rcases h2 with ⟨hq, hx, hlne, hl2⟩
                rcases b with ⟨q, l, x, r⟩
                simp at hq hx hlne hl2
                subst q
                subst x
                cases l with
                | nil => contradiction
                | cons a as =>
                    cases a <;> simp at hl2
                    simp [step, coyote, move] at hs
                    subst c'
                    refine ⟨n, conv2 ⟨A, s2 :: as, s0, r⟩, hd, ?_⟩
                    simp [Match, conv2]
                    cases r <;> simp
theorem EquivalenceForward : Targets.EquivalenceForward := by
  intro hhalt
  rcases hhalt with ⟨m, hm⟩
  induction m with
  | zero => simp [run] at hm
  | succ k ih =>
      rw [run_succ_last] at hm
      cases hk : run coyote k init with
      | none => exact ih hk
      | some c =>
          have hstop : step coyote c = none := by simpa [hk] using hm
          obtain ⟨n, d, hd, hmatch⟩ := coyote_match k c hk
          have hcfg : c.state = C ∧ c.head = s0 := (step_coyote_none_iff c).mp hstop
          rcases hmatch with heq | hS1 | hS2
          · subst d
            refine ⟨n + 1, ?_⟩
            rw [run_add, hd]
            simp [run, (step_twin_none_iff c).mpr hcfg]
          · rcases hS1 with ⟨h1, _⟩
            have h1' := h1
            simp [shape1] at h1'
            have hh : s0 = s2 := by
              rw [← hcfg.2]
              exact h1'.2.1
            simp at hh
          · rcases hS2 with ⟨h2, _⟩
            have h2' := h2
            simp [shape2] at h2'
            have hh : C = A := by
              rw [← hcfg.1]
              exact h2'.1
            simp at hh
end WilyCoyote.Solved
