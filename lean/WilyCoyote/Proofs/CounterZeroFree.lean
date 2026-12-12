import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# WC-115 `CounterZeroFree`

Every word of the counter is zero-free. Induction on `Counter` reduces this to
one step: a B-visit on a zero-free word leaves a zero-free word (and `cStep`
preserves zero-freeness since `flipSym` fixes `s0`).

The B-visit part is a local tape invariant. Along an isolated B-visit from a
zero-free word, the only possible 0s on visited cells are: the cell under the
head in states A/B/C reading 0, the cell just left of the head in state A, the
second cell left of the head in state B reading 0, and the cell just right of
the head in state C reading 2. In particular, when the head steps onto cell 0
there is no 0 on any cell ≥ 1, i.e. `c.right` is zero-free.

Contributed by an AI agent (DeepSeek Harness) for @opfromthestart.
Based on the BBChallenge community decomposition
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St
set_option linter.unusedSimpArgs false

@[simp] private theorem ite_one_le (P : Prop) [Decidable P] : (if P then 1 else 0 : Nat) ≤ 1 := by
  by_cases h : P <;> simp [h]

@[simp] private theorem mem_tail {a : Sym} {l : List Sym} : a ∈ l.tail → a ∈ l := by
  cases l with | nil => simp | cons x xs => intro h; simp at h ⊢; exact Or.inr h

private theorem mem_of_headD_eq {a : Sym} {l : List Sym} (h : l.head?.getD a = a) : a ∈ l ∨ l = [] := by
  cases l with
  | nil => exact Or.inr rfl
  | cons x xs => simp at h ⊢; exact Or.inl h.symm

private theorem headD_zero_cons {l : List Sym} (hne : l ≠ []) (hd : l.head?.getD s0 = s0) :
    ∃ xs, l = s0 :: xs := by
  cases l with
  | nil => contradiction
  | cons x xs =>
      simp at hd
      subst x
      exact ⟨xs, rfl⟩

private def Good (c : Config) : Prop :=
  (c.state = A → s0 ∉ c.left.drop 1 ∧ s0 ∉ c.right) ∧
  (c.state = B → c.head = s0 →
    s0 ∉ c.left.drop 2 ∧ List.count s0 (c.left.take 2) ≤ 1 ∧ s0 ∉ c.right) ∧
  (c.state = B → c.head ≠ s0 → s0 ∉ c.left ∧ s0 ∉ c.right) ∧
  (c.state = C → c.head = s1 → s0 ∉ c.left ∧ s0 ∉ c.right ∧ c.leftSym = s2) ∧
  (c.state = C → c.head = s2 → s0 ∉ c.left ∧ s0 ∉ c.right.drop 1) ∧
  (c.state = C → c.head = s0 → s0 ∉ c.left ∧ s0 ∉ c.right) ∧
  (c.state = A → c.head = s0 → c.left ≠ [] → c.leftSym = s0 → c.rightSym = s0)

private theorem good_step (c c' : Config) (h : step coyote c = some c') (hc : Good c) : Good c' := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [step, coyote, move, Good, Config.leftSym, List.count_cons] at h hc ⊢
  all_goals
    rcases h with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    simp_all [Config.leftSym, Config.rightSym, List.count_cons, List.headD, mem_of_headD_eq]
  all_goals
    repeat' (first | intro _ | constructor)
  all_goals
    have hmt := @mem_tail
    have hmd := @mem_of_headD_eq
    simp_all
  all_goals
    try (have hmemd := hmd (by assumption); simp_all)
  all_goals
    try (obtain ⟨xs, hxs⟩ := headD_zero_cons (by assumption) (by assumption); subst_vars; simp_all)

private def PosOK (c : Config) (p : Int) : Prop :=
  (1 ≤ p → (c.left.length : Int) = p - 1) ∧
  (p = 0 → c.head = s0)

private theorem pos_step (c c' : Config) (p p' : Int) (h : stepP (c, p) = some (c', p'))
    (hc : PosOK c p) (hp : 1 ≤ p) : PosOK c' p' := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, PosOK, coyote, move] at h hc ⊢
  all_goals
    rcases h with ⟨hcfg, hpp⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    repeat' (first | intro _ | constructor)
    all_goals
      try simp only [List.length_cons, List.length_nil] at hc ⊢
      omega

private theorem headD_eq_head_getD (w : List Sym) (a : Sym) : w.headD a = w.head?.getD a := by
  cases w <;> rfl

private theorem start_good (w : List Sym) (hz : ∀ y ∈ w, y ≠ s0) :
    Good ⟨B, [], w.head?.getD s0, w.tail⟩ := by
  have htail : s0 ∉ w.tail := by
    intro h
    cases w with
    | nil => simp at h
    | cons x xs =>
        simp at h ⊢
        exact hz s0 (by simp [h]) rfl
  simp [Good, htail]

private theorem start_pos (w : List Sym) : PosOK ⟨B, [], w.head?.getD s0, w.tail⟩ 1 := by
  simp [PosOK]

private theorem run_good_pos (w : List Sym) (hz : ∀ y ∈ w, y ≠ s0) :
    ∀ k c p, runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p) →
      (∀ j < k, ∀ d e, runP j (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, e) → 1 ≤ e) →
      Good c ∧ PosOK c p := by
  intro k
  induction k with
  | zero =>
      intro c p h hmin
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨start_good w hz, start_pos w⟩
  | succ j ih =>
      intro c p h hmin
      rw [runP_succ_last] at h
      cases hprev : runP j (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
      | none => simp [hprev] at h
      | some b =>
          rcases b with ⟨d, q⟩
          simp only [hprev, Option.bind_some] at h
          have hq : 1 ≤ q := hmin j (by omega) d q hprev
          rcases ih d q hprev (fun j' hj' d' e' h' => hmin j' (by omega) d' e' h') with ⟨hgood, hposq⟩
          have hstep : step coyote d = some c := by
            rcases d with ⟨ds, dl, dx, dr⟩
            cases ds <;> cases dx <;> cases dl <;> cases dr <;>
              simp [stepP, step, coyote, move] at h
            all_goals
              rcases h with ⟨hcfg, hpos⟩
              subst c
              rfl
          exact ⟨good_step d c hstep hgood, pos_step d c q p h hposq hq⟩

private theorem bvisit_zero_free (w v : List Sym) (hz : ∀ y ∈ w, y ≠ s0) :
    BVisit w v → ∀ y ∈ v, y ≠ s0 := by
  intro hv
  rcases hv with ⟨k, c, hk, hmin, hcv⟩
  have hk' : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, 0) := by
    simpa [headD_eq_head_getD] using hk
  have hmin' : ∀ j < k, ∀ d e, runP j (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, e) → 1 ≤ e := by
    intro j hj d e hje
    exact hmin j hj d e (by simpa [headD_eq_head_getD] using hje)
  rcases run_good_pos w hz k c 0 hk' hmin' with ⟨hgood, hpos⟩
  have hhead : c.head = s0 := hpos.2 rfl
  rcases c with ⟨s, l, x, r⟩
  simp only at hhead
  subst x
  rw [← hcv]
  intro y hy hys
  cases s <;> simp [Good] at hgood
  · exact hgood.1.2 (by simpa [hys] using hy)
  · exact hgood.2.2 (by simpa [hys] using hy)
  · exact hgood.2 (by simpa [hys] using hy)

private theorem cstep_zero_free (v : List Sym) (hz : ∀ y ∈ v, y ≠ s0) :
    ∀ y ∈ cStep v, y ≠ s0 := by
  cases v with
  | nil => simp [cStep]
  | cons a v =>
      cases v with
      | nil => simpa [cStep] using hz
      | cons b r =>
          simp [cStep]
          constructor
          · cases b
            · exact hz s0 (by simp)
            · simp [flipSym]
            · simp [flipSym]
          · intro y hy
            exact hz y (by simp [hy])

theorem CounterZeroFree : Targets.CounterZeroFree := by
  intro w hw
  induction hw with
  | start =>
      intro y hy
      simp at hy
      rcases hy with rfl | rfl <;> simp
  | tick _ ht ih =>
      rcases ht with ⟨v, hv, hw'⟩
      rw [hw']
      exact cstep_zero_free v (bvisit_zero_free _ v ih hv)

end WilyCoyote.Solved
