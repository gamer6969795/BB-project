import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Width cannot decrease under a Coyote step; after one step the visited
width is already at least two. Useful for the square-root-law targets. -/

namespace WilyCoyote.Solved
open Sym St

theorem width_step_ge (c d : Config) (h : step coyote c = some d) :
    c.width ≤ d.width := by
  rcases c with ⟨s, l, x, r⟩
  rcases d with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [step, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    rcases hp with ⟨hcl, hcx, hcr⟩
    subst cl
    subst cr
    simp_all
  all_goals omega

theorem width_run_ge_two : ∀ n c, run coyote n init = some c → 1 ≤ n → 2 ≤ c.width := by
  intro n
  induction n with
  | zero =>
      intro c h hn
      omega
  | succ k ih =>
      intro c h hn
      rw [run_succ_last] at h
      cases hk : run coyote k init with
      | none => simp [hk] at h
      | some d =>
          simp only [hk, Option.bind_some] at h
          cases k with
          | zero =>
              simp [run] at hk
              subst d
              rcases c with ⟨cs, cl, cx, cr⟩
              simp [step, coyote, move, init] at h
              rcases h with ⟨hcs, hcl, hcx, hcr⟩
              subst cs
              subst cl
              subst cx
              subst cr
              decide
          | succ k' =>
              have hwd := ih d hk (by omega)
              have hstep := width_step_ge d c h
              omega
theorem width_step_le_add_one (c d : Config) (h : step coyote c = some d) :
    d.width ≤ c.width + 1 := by
  rcases c with ⟨s, l, x, r⟩
  rcases d with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [step, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    rcases hp with ⟨hcl, hcx, hcr⟩
    subst cl
    subst cr
    simp_all
  all_goals omega
theorem width_run_le_add : ∀ m (c d : Config), run coyote m c = some d →
    d.width ≤ c.width + m := by
  intro m
  induction m with
  | zero =>
      intro c d h
      simp [run] at h
      subst d
      omega
  | succ k ih =>
      intro c d h
      rw [run_succ_last] at h
      cases hk : run coyote k c with
      | none => simp [hk] at h
      | some e =>
          simp only [hk, Option.bind_some] at h
          have he := ih c e hk
          have hs := width_step_le_add_one e d h
          omega
end WilyCoyote.Solved
