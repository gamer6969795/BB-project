import WilyCoyote.Targets
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# Left-end monotonicity helper

`lo(c,p) = p - c.left.length` is the leftmost visited cell. It never increases,
decreases by at most one per Coyote step, and satisfies `lo >= -n` after `n`
steps. Together with RightEndMono this bounds the visited width.

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
-/

namespace WilyCoyote.Solved
open Sym St

private def lo (c : Config) (p : Int) : Int := p - (c.left.length : Int)

private theorem lo_step_le (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : lo c' q ≤ lo c p := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, lo] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [lo] <;> omega

private theorem lo_step_ge_one (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : lo c p - 1 ≤ lo c' q := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, lo] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [lo] <;> omega

theorem lo_run_ge : ∀ n c p, At n c p → -(n : Int) ≤ lo c p := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [lo, init]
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
          have hs := lo_step_ge_one c' c p' p h
          omega

theorem lo_run_le_zero : ∀ n c p, At n c p → p - (c.left.length : Int) ≤ 0 := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init]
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
          rcases c' with ⟨s, l, x, r⟩
          cases s <;> cases x <;> cases l <;> cases r <;>
            simp [stepP, coyote, move] at h ⊢
          all_goals
            rcases h with ⟨rfl, rfl⟩
            simp at hb ⊢
            omega

end WilyCoyote.Solved
