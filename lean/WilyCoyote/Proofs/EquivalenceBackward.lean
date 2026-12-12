import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.CRunsShort
/-!
# WC-099 `EquivalenceBackward`

If the twin (#532) halts, so does Wily Coyote (#531).  The two machines agree
except when state C reads a 1: the twin takes one step (write 1, move right,
enter B), while Coyote takes three (write 0, step left onto the 2, step right
and enter B from A reading 0), reaching exactly the same configuration.  Hence
every twin-reachable configuration is Coyote-reachable, with a larger step
index, and the two halting configurations coincide.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/
namespace WilyCoyote.Solved
open Sym St

private theorem coyote_three_of_C1 (c c' : Config) (hq : c.state = C) (hx : c.head = s1) (hshort : c.leftSym = s2)
    (h : step twin c = some c') : run coyote 3 c = some c' := by
  rcases c with ⟨q, l, x, r⟩
  simp only at hq hx
  subst q; subst x
  cases l with
  | nil => simp [Config.leftSym] at hshort
  | cons a as =>
      cases a <;> simp [Config.leftSym] at hshort ⊢
      cases r <;> simp [run, step, coyote, twin, move] at h ⊢ <;> assumption

private theorem twin_to_coyote : ∀ n c, run twin n init = some c → ∃ m, run coyote m init = some c := by
  intro n
  induction n with
  | zero =>
      intro c h
      simp [run] at h
      subst c
      exact ⟨0, rfl⟩
  | succ k ih =>
      intro c h
      have hsplit := run_add twin k 1 init
      rw [hsplit] at h
      cases hk : run twin k init with
      | none => simp [hk] at h
      | some d =>
          simp only [hk, Option.bind_some] at h
          simp only [run] at h
          cases hs : step twin d with
          | none => simp [hs] at h
          | some c' =>
              simp [hs] at h
              subst c
              obtain ⟨m, hm⟩ := ih d hk
              have hdre : Reachable d := ⟨m, hm⟩
              by_cases hcase : d.state = C ∧ d.head = s1
              · have hshort := CRunsShort d hdre hcase.1 hcase.2
                have hrun3 := coyote_three_of_C1 d c' hcase.1 hcase.2 hshort hs
                refine ⟨m + 3, ?_⟩
                rw [run_add, hm]
                simp only [Option.bind_some]
                exact hrun3
              · have hstep : step coyote d = some c' := by
                  rcases d with ⟨q, l, x, r⟩
                  cases q <;> cases x <;> simp [step, coyote, twin, move] at hcase hs ⊢ <;> assumption
                refine ⟨m + 1, ?_⟩
                rw [run_add, hm]
                simpa [run] using hstep

theorem EquivalenceBackward : Targets.EquivalenceBackward := by
  intro h
  rcases h with ⟨n, hn⟩
  induction n with
  | zero => simp [run] at hn
  | succ k ih =>
      cases hkr : run twin k init with
      | none => exact ih hkr
      | some c =>
          rw [run_add] at hn
          simp [hkr] at hn
          simp only [run] at hn
          cases hs : step twin c with
          | none =>
              obtain ⟨m, hm⟩ := twin_to_coyote k c hkr
              refine ⟨m + 1, ?_⟩
              rw [run_add, hm]
              have hc : step coyote c = none := (step_coyote_none_iff c).mpr ((step_twin_none_iff c).mp hs)
              simpa [run] using hc
          | some c' => simp [hs] at hn


end WilyCoyote.Solved
