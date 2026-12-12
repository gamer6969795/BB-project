import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-!
# WC-076 `LeftRegionAlternates`

The left region of the nonpositive tape stays alternating: every visited cell
strictly to the left of the head, up to and including the leftmost visited
cell, alternates `s1, s2, s1, ...` from that leftmost cell.

The proof is a `runP` induction over a joint invariant recording the alternating
left prefix, its parity relative to the state/head pair, the determined
right-head and right-tail symbols at nonpositive positions, a nonnegative
right end, and the exclusion of B at the left end.

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
Based on the Wily Coyote holdout description at https://wiki.bbchallenge.org/wiki/Wily_Coyote
-/

namespace WilyCoyote.Solved
open Sym St

private def nxt : Sym → Sym
  | s0 => s2 | s1 => s2 | s2 => s1

private def phase (q : St) (x : Sym) : Sym :=
  match q, x with
  | A, s0 => s2 | A, s1 => s1 | A, s2 => s2
  | B, s2 => s1
  | C, s1 => s2 | C, s2 => s0
  | _, _ => s0

private def Alt (c : Config) (p : Int) : Prop :=
  ∀ i, i < c.left.length → p - 1 - (i : Int) ≤ 0 →
    c.left.getD i s0 = if (c.left.length - 1 - i) % 2 = 0 then s1 else s2

private def ParOK (c : Config) (p : Int) : Prop :=
  p ≤ 0 →
    ((c.state = A → c.head = s0 → c.left.length % 2 = 0) ∧
     (c.state = A → c.head = s1 → c.left.length % 2 = 0) ∧
     (c.state = C → c.head = s1 → c.left.length % 2 = 0) ∧
     (c.state = A → c.head = s2 → c.left.length % 2 = 1) ∧
     (c.state = B → c.head = s2 → c.left.length % 2 = 1) ∧
     (c.state = C → c.head = s2 → c.left.length % 2 = 1) ∧
     (c.state = B → c.head = s2))

private def RHeadOK (c : Config) (p : Int) : Prop :=
  p ≤ -1 → c.rightSym = phase c.state c.head

private def RTailOK (c : Config) (p : Int) : Prop :=
  ∀ j, 1 ≤ j → j < c.right.length → p + (j : Int) ≤ -1 →
    c.right.getD j s0 = nxt (c.right.getD (j - 1) s0)

private def EmptyOK (c : Config) (p : Int) : Prop :=
  c.left = [] → c.right = [] → p = 0

private def HiOK (c : Config) (p : Int) : Prop := 0 ≤ p + (c.right.length : Int)
private def BLeftNE (c : Config) : Prop := c.state = B → c.left ≠ []

private def Inv (c : Config) (p : Int) : Prop :=
  Alt c p ∧ ParOK c p ∧ RHeadOK c p ∧ RTailOK c p ∧ EmptyOK c p ∧
    HiOK c p ∧ BLeftNE c

private theorem runP_succ_last (n : Nat) (x : Config × Int) :
    runP (n + 1) x = (runP n x).bind stepP := by
  induction n generalizing x with
  | zero => simp [runP]
  | succ k ih =>
      simp only [runP]
      cases h : stepP x with
      | none => simp [h]
      | some y => simpa [runP] using ih y

private theorem alt_head_s2 (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length → q - 1 - (i : Int) ≤ 0 →
      l[i]?.getD s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2)
    (hPar : q ≤ 0 → l.length % 2 = 0) (hl : l ≠ []) (hq : q ≤ 0) :
    l[0]?.getD s0 = s2 := by
  have hp := hPar hq
  have hlen : 1 ≤ l.length := by cases l with | nil => contradiction | cons => simp
  have h0 := hAlt 0 (by omega) (by omega)
  simp at h0
  have hmod : (l.length - 1) % 2 ≠ 0 := by omega
  simpa [hmod] using h0

private theorem alt_tail (w : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length → q - 1 - (i : Int) ≤ 0 →
      l[i]?.getD s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2) :
    ∀ j, j < l.length → q - 1 - (j : Int) ≤ 0 →
      (w :: l)[j + 1]?.getD s0 = if ((l.length + 1) - 1 - (j + 1)) % 2 = 0 then s1 else s2 := by
  intro j hj hc
  have heq : l.length - 1 - j = l.length - (j + 1) := by omega
  simpa [heq] using hAlt j hj hc

private theorem alt_drop (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2) :
    ∀ i, i < l.length → q - 1 - 1 - (i : Int) ≤ 0 →
      l[i]?.getD s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2 := by
  intro i hi hc
  have h := hAlt (i + 1) (by omega) (by omega)
  have heq : l.length - (i + 1) = l.length - 1 - i := by omega
  simpa [heq] using h

private theorem alt_shift_all (w : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length → q - 1 - (i : Int) ≤ 0 →
      l[i]?.getD s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2)
    (hw : (w :: l)[0]?.getD s0 = if l.length % 2 = 0 then s1 else s2) :
    ∀ i, i < l.length + 1 → q - (i : Int) ≤ 0 →
      (w :: l)[i]?.getD s0 = if ((l.length + 1) - 1 - i) % 2 = 0 then s1 else s2 := by
  intro i hi hc
  cases i with
  | zero => simpa using hw
  | succ j =>
      have h := hAlt j (by omega) (by omega)
      have heq : l.length - 1 - j = l.length - (j + 1) := by omega
      simpa [heq] using h

private theorem alt_drop_all (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2) :
    ∀ i, i < l.length → q - 1 - 1 - (i : Int) ≤ 0 →
      l[i]?.getD s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2 := by
  intro i hi hc
  have h := hAlt (i + 1) (by omega) (by omega)
  have heq : l.length - (i + 1) = l.length - 1 - i := by omega
  simpa [heq] using h

private theorem getD_cons_of_pos (a : Sym) (l : List Sym) (j : Nat) (hj : 1 ≤ j) :
    (a :: l)[j]?.getD s0 = l[j - 1]?.getD s0 := by
  cases j with
  | zero => omega
  | succ j' => simp

private theorem rtail_shift (r : List Sym) (q : Int)
    (hRT : ∀ j, 1 ≤ j → j < r.length → q + (j : Int) ≤ -1 →
      r[j]?.getD s0 = nxt (r[j - 1]?.getD s0)) :
    ∀ j, 1 ≤ j → j < r.tail.length → q + 1 + (j : Int) ≤ -1 →
      r.tail[j]?.getD s0 = nxt (r.tail[j - 1]?.getD s0) := by
  intro j hj hjlen hc
  cases r with
  | nil => simp at hjlen
  | cons a r' =>
    simp only [List.tail_cons, List.length_cons] at hjlen ⊢
    have hjlen' : j + 1 < r'.length + 1 := by omega
    have h := hRT (j + 1) (by omega) hjlen' (by omega)
    have hidx : j + 1 - 1 = j := by omega
    simp [hidx] at h
    rw [getD_cons_of_pos a r' j hj] at h
    simpa using h

private theorem par_of_alt_eq_s2 (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2)
    (hc : q - 1 ≤ 0) (hx : x = s2) : l.length % 2 = 1 := by
  have h0 := hAlt 0 (by simp) (by omega)
  by_cases hp : l.length % 2 = 0
  · simp [hx, hp] at h0
  · simp [hx, hp] at h0
    have hlt : l.length % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

private theorem par_of_alt_eq_s1 (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2)
    (hc : q - 1 ≤ 0) (hx : x = s1) : l.length % 2 = 0 := by
  have h0 := hAlt 0 (by simp) (by omega)
  by_cases hp : l.length % 2 = 0
  · simp [hx, hp] at h0
    exact hp
  · simp [hx, hp] at h0

private theorem rtail_shift_dep (r : List Sym) (q : Int)
    (hRT : ∀ j, 1 ≤ j → ∀ (a : j < r.length), q + (j : Int) ≤ -1 →
      r[j]?.getD s0 = nxt (r[j - 1]?.getD s0)) :
    ∀ j, 1 ≤ j → j < r.tail.length → q + 1 + (j : Int) ≤ -1 →
      r.tail[j]?.getD s0 = nxt (r.tail[j - 1]?.getD s0) := by
  intro j hj hjlen hc
  cases r with
  | nil => simp at hjlen
  | cons a r' =>
    simp only [List.tail_cons] at hjlen ⊢
    have hjlen' : j + 1 < r'.length + 1 := by omega
    have h := hRT (j + 1) (by omega) hjlen' (by omega)
    have hidx : j + 1 - 1 = j := by omega
    simp [hidx] at h
    rw [getD_cons_of_pos a r' j hj] at h
    simpa using h

private theorem alt_head_ne_s0 (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2)
    (hc : q - 1 ≤ 0) : x ≠ s0 := by
  intro hx
  have h0 := hAlt 0 (by simp) (by omega)
  by_cases hp : l.length % 2 = 0 <;> simp [hx, hp] at h0

private theorem alt_head_eq_s2 (x : Sym) (l : List Sym) (q : Int)
    (hAlt : ∀ i, i < l.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (x :: l)[i]?.getD s0 = if (l.length - i) % 2 = 0 then s1 else s2)
    (hPar : q ≤ 0 → (l.length + 1) % 2 = 0) (hq : q ≤ 0) : x = s2 := by
  have h0 := hAlt 0 (by simp) (by omega)
  have hp : l.length % 2 = 1 := by have := hPar hq; omega
  simpa [hp] using h0

private theorem alt_prepend (w a : Sym) (t : List Sym) (q : Int)
    (hAlt : ∀ i, i < t.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (a :: t)[i]?.getD s0 = if (t.length - i) % 2 = 0 then s1 else s2)
    (hw : q ≤ 0 → w = if (t.length + 1) % 2 = 0 then s1 else s2) :
    ∀ i, i < t.length + 2 → q - (i : Int) ≤ 0 →
      (w :: a :: t)[i]?.getD s0 = if (t.length + 1 - i) % 2 = 0 then s1 else s2 := by
  intro i hi hc
  cases i with
  | zero => simpa using hw (by omega)
  | succ j =>
      have h := hAlt j (by omega) (by omega)
      have heq : t.length + 1 - (j + 1) = t.length - j := by omega
      simpa [heq] using h

private theorem par_drop (a : Sym) (t : List Sym) (q : Int)
    (hAlt : ∀ i, i < t.length + 1 → q - 1 - (i : Int) ≤ 0 →
      (a :: t)[i]?.getD s0 = if (t.length - i) % 2 = 0 then s1 else s2)
    (hc : q - 1 ≤ 0) :
    (a = s0 → t.length % 2 = 0) ∧
      (a = s1 → t.length % 2 = 0) ∧ (a = s2 → t.length % 2 = 1) := by
  constructor
  · intro ha
    exact False.elim (alt_head_ne_s0 a t q hAlt hc ha)
  · constructor
    · exact par_of_alt_eq_s1 a t q hAlt hc
    · exact par_of_alt_eq_s2 a t q hAlt hc

private theorem par_shift_B (t : List Sym) (q : Int) (nh : Sym)
    (hPar : q ≤ 0 → (t.length + 1) % 2 = 0) (hRH : q ≤ -1 → nh = s2) :
    q + 1 ≤ 0 → (nh = s2 → (t.length + 2) % 2 = 1) ∧ nh = s2 := by
  intro hc
  have hp := hPar (by omega)
  have hh := hRH (by omega)
  subst nh
  constructor
  · omega
  · rfl

private theorem par_shift_C (t : List Sym) (q : Int) (nh : Sym)
    (hPar : q ≤ 0 → (t.length + 1) % 2 = 1) (hRH : q ≤ -1 → nh = s1) :
    q + 1 ≤ 0 → (nh = s1 → (t.length + 2) % 2 = 0) ∧
      (nh = s2 → (t.length + 2) % 2 = 1) := by
  intro hc
  have hp := hPar (by omega)
  have hh := hRH (by omega)
  subst nh
  constructor
  · omega
  · simp

private theorem par_shift_A (t : List Sym) (q : Int) (nh : Sym)
    (hPar : q ≤ 0 → (t.length + 1) % 2 = 1) (hRH : q ≤ -1 → nh = s0) :
    q + 1 ≤ 0 → (nh = s0 → (t.length + 2) % 2 = 0) ∧
      (nh = s1 → (t.length + 2) % 2 = 0) ∧ (nh = s2 → (t.length + 2) % 2 = 1) := by
  intro hc
  have hp := hPar (by omega)
  have hh := hRH (by omega)
  subst nh
  constructor
  · omega
  · constructor <;> simp

private theorem rtail_prepend (w : Sym) (r : List Sym) (q : Int)
    (hHead : q ≤ -1 → r[0]?.getD s0 = nxt w)
    (hRT : ∀ j, 1 ≤ j → j < r.length → q + (j : Int) ≤ -1 →
      r[j]?.getD s0 = nxt (r[j - 1]?.getD s0)) :
    ∀ j, 1 ≤ j → j < (w :: r).length → q - 1 + (j : Int) ≤ -1 →
      (w :: r)[j]?.getD s0 = nxt ((w :: r)[j - 1]?.getD s0) := by
  intro j hj hjlen hc
  cases j with
  | zero => omega
  | succ j' =>
      cases j' with
      | zero =>
          cases r with
          | nil => simp at hjlen
          | cons a rt =>
              simpa using hHead (by omega)
      | succ j'' =>
          rw [getD_cons_of_pos w r (j'' + 2) (by omega)]
          have hidx1 : j'' + 2 - 1 = j'' + 1 := by omega
          rw [hidx1]
          rw [getD_cons_of_pos w r (j'' + 1) (by omega)]
          have hidx3 : j'' + 1 - 1 = j'' := by omega
          rw [hidx3]
          have hj1 : 1 ≤ j'' + 1 := by omega
          have hjlen' : j'' + 1 < r.length := by
            simp only [List.length_cons] at hjlen
            omega
          have hc' : q + (j'' + 1 : Int) ≤ -1 := by omega
          exact hRT (j'' + 1) hj1 hjlen' hc'

private theorem rhead_shift (a : Sym) (t : List Sym) (q : Int) (ph : Sym) (target : Sym)
    (hRH : q ≤ -1 → a = ph)
    (hRT : ∀ j, 1 ≤ j → j < (a :: t).length → q + (j : Int) ≤ -1 →
      (a :: t)[j]?.getD s0 = nxt ((a :: t)[j - 1]?.getD s0))
    (hHi : 0 ≤ q + ((a :: t).length : Int)) (hlink : nxt ph = target) :
    q + 1 ≤ -1 → t.headD s0 = target := by
  intro hc
  cases t with
  | nil =>
      simp at hHi
      omega
  | cons b t' =>
      simp only [List.headD_cons]
      have ha := hRH (by omega)
      have h1 := hRT 1 (by omega) (by simp) (by omega)
      simp at h1
      rw [ha] at h1
      simpa [hlink] using h1

theorem LeftRegionAlternates : Targets.LeftRegionAlternates := by
  have H : ∀ n c p, At n c p → Inv c p := by
    intro n
    induction n with
    | zero =>
        intro c p hat
        unfold At at hat
        simp only [runP, Option.some.injEq] at hat
        rcases hat with ⟨rfl, rfl⟩
        simp [Inv, Alt, ParOK, RHeadOK, RTailOK, EmptyOK, HiOK, BLeftNE, phase, init]
    | succ k ih =>
        intro c p hat
        unfold At at hat
        rw [runP_succ_last] at hat
        cases hk : runP k (init, 0) with
        | none => simp [hk] at hat
        | some bq =>
            simp only [hk, Option.bind_some] at hat
            rcases bq with ⟨b, q⟩
            have halt := ih b q hk
            have hAlt := halt.1
            have hPar := halt.2.1
            have hRH := halt.2.2.1
            have hRT := halt.2.2.2.1
            have hEmpty := halt.2.2.2.2.1
            have hHi := halt.2.2.2.2.2.1
            have hBL := halt.2.2.2.2.2.2
            rcases b with ⟨st, l, x, r⟩
            cases st <;> cases x <;> cases l <;> cases r <;>
              simp [stepP, step, coyote, move] at hat hAlt hPar hRH hRT hEmpty hHi hBL ⊢
            all_goals
              try contradiction
              rcases hat with ⟨rfl, rfl⟩
              simp [Inv, Alt, ParOK, RHeadOK, RTailOK, EmptyOK, HiOK, BLeftNE, phase, nxt, Config.rightSym] at hAlt hPar hRH hRT hEmpty hHi hBL ⊢
            case some.A.s0.nil.nil =>
              constructor <;> omega
            case some.A.s0.nil.cons =>
              rename_i aR tR
              constructor
              · intro hc; exact hRH (by omega)
              · constructor
                · intro hc
                  have hq : q ≤ -1 := by omega
                  have hh := hRH hq
                  have hs := rhead_shift aR tR q s2 s1 hRH hRT hHi rfl hc
                  simpa [hh] using hs
                · constructor
                  · exact rtail_shift (aR :: tR) q hRT
                  · omega
            case some.A.s0.cons.nil =>
              rename_i aL tL
              constructor
              · apply alt_prepend s1 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · constructor <;> omega
            case some.A.s0.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · apply alt_prepend s1 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · constructor
                · exact par_shift_B tL q aR hPar hRH
                · constructor
                  · intro hc
                    have hq : q ≤ -1 := by omega
                    have hh := hRH hq
                    have hs := rhead_shift aR tR q s2 s1 hRH hRT hHi rfl hc
                    simpa [hh] using hs
                  · constructor
                    · exact rtail_shift (aR :: tR) q hRT
                    · omega
            case some.A.s1.nil.nil =>
              constructor
              · intro j hj hj0; omega
              · omega
            case some.A.s1.nil.cons =>
              rename_i aR tR
              constructor
              · have hHead : q ≤ -1 → aR = nxt s2 := by
                    intro hq
                    have h := hRH hq
                    simpa [nxt] using h
                exact rtail_prepend s2 (aR :: tR) q hHead hRT
              · omega
            case some.A.s1.cons.nil =>
              rename_i aL tL
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 1 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · intro j hj hjlen; omega
                    · omega
            case some.A.s1.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 1 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · have hHead : q ≤ -1 → aR = nxt s2 := by
                        intro hq
                        have h := hRH hq
                        simpa [nxt] using h
                      exact rtail_prepend s2 (aR :: tR) q hHead hRT
                    · omega
            case some.A.s2.nil.nil =>
              exfalso; omega
            case some.A.s2.nil.cons =>
              rename_i aR tR
              constructor
              · omega
              · constructor
                · have hHead : q ≤ -1 → aR = nxt s1 := by
                    intro hq
                    have h := hRH hq
                    simpa [nxt] using h
                  exact rtail_prepend s1 (aR :: tR) q hHead hRT
                · omega
            case some.A.s2.cons.nil =>
              rename_i aL tL
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 0 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · intro j hj hjlen; omega
                    · omega
            case some.A.s2.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 0 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · have hHead : q ≤ -1 → aR = nxt s1 := by
                        intro hq
                        have h := hRH hq
                        simpa [nxt] using h
                      exact rtail_prepend s1 (aR :: tR) q hHead hRT
                    · omega
            case some.B.s0.cons.nil =>
              rename_i aL tL
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc; omega
                  · constructor
                    · intro j hj hjlen; omega
                    · omega
            case some.B.s0.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact par_drop aL tL q hAlt hc
                · constructor
                  · intro hc; omega
                  · constructor
                    · intro j hj hjlen hc; omega
                    · omega
            case some.B.s1.cons.nil =>
              rename_i aL tL
              constructor
              · apply alt_prepend s0 aL tL q hAlt
                intro hq; omega
              · constructor
                · intro hc; omega
                · constructor <;> omega
            case some.B.s1.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · apply alt_prepend s0 aL tL q hAlt
                intro hq; omega
              · constructor
                · intro hc; omega
                · constructor
                  · intro hc; omega
                  · constructor
                    · exact rtail_shift (aR :: tR) q hRT
                    · omega
            case some.B.s2.cons.nil =>
              rename_i aL tL
              constructor
              · apply alt_prepend s2 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · omega
            case some.B.s2.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · apply alt_prepend s2 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · constructor
                · exact par_shift_C tL q aR hPar hRH
                · constructor
                  · intro hc
                    have hq : q ≤ -1 := by omega
                    have hh := hRH hq
                    have hs := rhead_shift aR tR q s1 s2 hRH hRT hHi rfl hc
                    simpa [hh] using hs
                  · constructor
                    · exact rtail_shift (aR :: tR) q hRT
                    · omega
            case some.C.s1.nil.nil =>
              constructor
              · intro j hj hj0; omega
              · omega
            case some.C.s1.nil.cons =>
              rename_i aR tR
              constructor
              · have hHead : q ≤ -1 → aR = nxt s0 := by
                    intro hq
                    have h := hRH hq
                    simpa [nxt] using h
                exact rtail_prepend s0 (aR :: tR) q hHead hRT
              · omega
            case some.C.s1.cons.nil =>
              rename_i aL tL
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact (par_drop aL tL q hAlt hc).2
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 1 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · intro j hj hjlen; omega
                    · omega
            case some.C.s1.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · exact alt_drop aL tL q hAlt
              · constructor
                · intro hc
                  exact (par_drop aL tL q hAlt hc).2
                · constructor
                  · intro hc
                    have hq : q ≤ 0 := by omega
                    have hp := hPar hq
                    have ha := hAlt 0 (by simp) (by omega)
                    have ht : tL.length % 2 = 1 := by omega
                    simp [ht] at ha
                    simp [ha]
                  · constructor
                    · have hHead : q ≤ -1 → aR = nxt s0 := by
                        intro hq
                        have h := hRH hq
                        simpa [nxt] using h
                      exact rtail_prepend s0 (aR :: tR) q hHead hRT
                    · omega
            case some.C.s2.nil.nil =>
              exfalso; omega
            case some.C.s2.nil.cons =>
              rename_i aR tR
              constructor
              · exact hPar
              · constructor
                · intro hc; omega
                · constructor
                  · intro hc; omega
                  · constructor
                    · exact rtail_shift (aR :: tR) q hRT
                    · omega
            case some.C.s2.cons.nil =>
              rename_i aL tL
              constructor
              · apply alt_prepend s2 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · constructor
                · intro hc
                  have hp := hPar (by omega)
                  omega
                · constructor <;> omega
            case some.C.s2.cons.cons =>
              rename_i aL tL aR tR
              constructor
              · apply alt_prepend s2 aL tL q hAlt
                intro hq
                have hp := hPar hq
                simp [hp]
              · constructor
                · exact par_shift_A tL q aR hPar hRH
                · constructor
                  · intro hc
                    have hq : q ≤ -1 := by omega
                    have hh := hRH hq
                    have hs := rhead_shift aR tR q s0 s2 hRH hRT hHi rfl hc
                    simpa [hh] using hs
                  · constructor
                    · exact rtail_shift (aR :: tR) q hRT
                    · omega
  intro n c p hat i hi hpos
  exact (H n c p hat).1 i hi hpos
end WilyCoyote.Solved
