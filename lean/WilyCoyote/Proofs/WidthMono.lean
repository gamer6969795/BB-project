import WilyCoyote.Targets
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# Width monotonicity helper

The visited width `c.width = c.left.length + 1 + c.right.length` never
decreases, increases by at most one per Coyote step, and is therefore at most
`n + 1` after `n` steps. Useful for the square-root law (WC-079/WC-080).

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
-/

namespace WilyCoyote.Solved
open Sym St

private theorem width_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.width ≤ c'.width := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.width] <;> omega

private theorem width_step_le_one (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c'.width ≤ c.width + 1 := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.width] <;> omega

theorem width_run_le : ∀ n c p, At n c p → c.width ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, Config.width]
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
          have hs := width_step_le_one c' c p' p h
          omega

private def lo' (c : Config) (p : Int) : Int := p - (c.left.length : Int)

theorem width_eq_span (c : Config) (p : Int) :
    (c.width : Int) = c.hiCell p - lo' c p + 1 := by
  simp [Config.width, Config.hiCell, lo']
  omega

end WilyCoyote.Solved
