import WilyCoyote.Targets
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# Right-end monotonicity helper

`hiCell p = p + right.length` is the rightmost visited cell. It never
decreases under a Coyote step, hence never decreases along a run. Useful for
the logarithmic right-end bounds (WC-081/WC-082).

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
-/

namespace WilyCoyote.Solved
open Sym St

private theorem hi_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.hiCell p ≤ c'.hiCell q := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move, Config.hiCell] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.hiCell] <;> omega

theorem hi_run_mono : ∀ n c p, At n c p → 0 ≤ c.hiCell p := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, Config.hiCell]
  | succ k ih =>
      intro c p h
      unfold At at h
      rw [runP_succ_last] at h
      cases hk : runP k (init, 0) with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          rcases b with ⟨c', p'⟩
          have hb := ih c' p' hk
          have hstep := hi_step_ge c' c p' p h; omega

private theorem hi_step_le_one (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c'.hiCell q ≤ c.hiCell p + 1 := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.hiCell] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.hiCell] <;> omega

theorem hi_run_le : ∀ n c p, At n c p → c.hiCell p ≤ (n : Int) := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, Config.hiCell]
  | succ k ih =>
      intro c p h
      unfold At at h
      rw [runP_succ_last] at h
      cases hk : runP k (init, 0) with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          rcases b with ⟨c', p'⟩
          have hb := ih c' p' hk
          have hs := hi_step_le_one c' c p' p h
          omega

end WilyCoyote.Solved
