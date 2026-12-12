import WilyCoyote.Targets
import WilyCoyote.Proofs.LeftRegionAlternates
namespace WilyCoyote.Solved
open Sym St

private theorem right_len_step (n : Nat) (c c' : Config) (p p' : Int)
    (hlen : (c.right.length : Int) + p = (n : Int) + 1)
    (hle' : p' ≤ n) (h : stepP (c, p) = some (c', p')) :
    (c'.right.length : Int) + p' = (n : Int) + 1 := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hp'eq⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    subst p'
    simp at hlen hle' ⊢
    omega

private theorem right_len_run : ∀ k q x r c p,
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → e ≤ r.length) →
    (c.right.length : Int) + p = (r.length : Int) + 1 := by
  intro k
  induction k with
  | zero =>
      intro q x r c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro q x r c p h hsafe
      have hple : p ≤ r.length := hsafe (k+1) (by omega) c p h
      rw [runP_succ_last] at h
      cases hk : runP k (⟨q, [], x, r⟩, 1) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨c0, p0⟩
          simp only [hk, Option.bind_some] at h
          have hsafe0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → e ≤ r.length := by
            intro j hj d e hd
            exact hsafe j (by omega) d e hd
          have hlen0 := ih q x r c0 p0 hk hsafe0
          have hs := right_len_step r.length c0 c p0 p hlen0 hple h
          omega

private theorem stepP_frame_right (c c' : Config) (p p' : Int) (t : List Sym)
    (h : stepP (c, p) = some (c', p')) (hne : c.right ≠ []) :
    stepP (⟨c.state, c.left, c.head, c.right ++ t⟩, p) =
      some (⟨c'.state, c'.left, c'.head, c'.right ++ t⟩, p') := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    simp at hne
  all_goals
    rcases h with ⟨hcfg, hp'eq⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    subst p'
    simp <;> omega

private theorem runP_frame_right_aux :
  ∀ (k : Nat) (q : St) (x : Sym) (r t : List Sym) (c : Config) (p : Int),
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → e ≤ r.length) →
    runP k (⟨q, [], x, r ++ t⟩, 1) = some (⟨c.state, c.left, c.head, c.right ++ t⟩, p) ∧
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r ++ t⟩, 1) = some (d, e) →
      ∃ d0 e0, runP j (⟨q, [], x, r⟩, 1) = some (d0, e0) ∧ e = e0 ∧
        d = ⟨d0.state, d0.left, d0.head, d0.right ++ t⟩) := by
  intro k
  induction k with
  | zero =>
      intro q x r t c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      constructor
      · rfl
      · intro j hj d e hd
        have hj0 : j = 0 := by omega
        subst j
        change some (⟨q, [], x, r ++ t⟩, (1 : Int)) = some (d, e) at hd
        cases hd
        exact ⟨⟨q, [], x, r⟩, 1, rfl, rfl, rfl⟩
  | succ k ih =>
      intro q x r t c p h hsafe
      have hall := h
      rw [runP_succ_last] at h
      cases hk : runP k (⟨q, [], x, r⟩, 1) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨c0, p0⟩
          simp only [hk, Option.bind_some] at h
          have hsafe0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → e ≤ r.length := by
            intro j hj d e hd
            exact hsafe j (by omega) d e hd
          have ih0 := ih q x r t c0 p0 hk hsafe0
          rcases ih0 with ⟨hpfx, hpfxall⟩
          have hp0 : p0 ≤ r.length := hsafe0 k (by omega) c0 p0 hk
          have hlen0 := right_len_run k q x r c0 p0 hk hsafe0
          have hne0 : c0.right ≠ [] := by
            intro hnil
            rw [hnil] at hlen0
            simp at hlen0
            omega
          have hstep : stepP (⟨c0.state, c0.left, c0.head, c0.right ++ t⟩, p0) =
              some (⟨c.state, c.left, c.head, c.right ++ t⟩, p) :=
            stepP_frame_right c0 c p0 p t h hne0
          rw [runP_succ_last, hpfx]
          simp only [Option.bind_some]
          rw [hstep]
          constructor
          · rfl
          · intro j hj d e hd
            by_cases hjk : j ≤ k
            · have hres := hpfxall j hjk d e hd
              rcases hres with ⟨d0, e0, hd0, he, hddef⟩
              exact ⟨d0, e0, hd0, he, by rw [hddef]⟩
            · have hj_eq : j = k + 1 := by omega
              subst j
              have hd' : runP (k + 1) (⟨q, [], x, r ++ t⟩, 1) =
                  some (⟨c.state, c.left, c.head, c.right ++ t⟩, p) := by
                rw [runP_succ_last, hpfx]
                simp only [Option.bind_some]
                rw [hstep]
              rw [hd'] at hd
              cases hd
              exact ⟨c, p, hall, rfl, rfl⟩

theorem RunFrameRight : Targets.RunFrameRight := by
  intro k q x r t c p h hsafe
  exact (runP_frame_right_aux k q x r t c p h hsafe).1
end WilyCoyote.Solved
