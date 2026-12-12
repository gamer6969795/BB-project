import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
namespace WilyCoyote.Solved
open Sym St

theorem stepP_fst (c c' : Config) (p p' : Int)
    (h : stepP (c, p) = some (c', p')) : step coyote c = some c' := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨h1, hp⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    simp

theorem stepP_none (c : Config) (p : Int)
    (h : stepP (c, p) = none) : step coyote c = none := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h ⊢

theorem reachable_at : ∀ n c, run coyote n init = some c → ∃ p, At n c p := by
  intro n
  induction n with
  | zero =>
      intro c h
      simp [run] at h
      rcases h with rfl
      exact ⟨0, rfl⟩
  | succ n ih =>
      intro c h
      rw [run_succ_last] at h
      cases hprev : run coyote n init with
      | none => simp [hprev] at h
      | some d =>
          rcases ih d hprev with ⟨p, hp⟩
          simp only [hprev, Option.bind_some] at h
          unfold At at hp ⊢
          rw [runP_succ_last, hp]
          simp only [Option.bind_some]
          -- stepP's position component is p + direction
          cases hstep : stepP (d, p) with
          | none =>
              have hnone : step coyote d = none := stepP_none d p hstep
              rw [hnone] at h
              contradiction
          | some b =>
              rcases b with ⟨e, q⟩
              have heq : e = c := by
                have hc : step coyote d = some c := h
                have he : step coyote d = some e := stepP_fst d e p q hstep
                rw [hc] at he
                injection he with hEq
                exact hEq.symm
              exact ⟨q, by simpa [hstep, heq]⟩
end WilyCoyote.Solved
