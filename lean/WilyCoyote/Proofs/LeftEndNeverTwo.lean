import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-074 `LeftEndNeverTwo`

The leftmost visited cell is never a 2. Derived by combining two already-proved
facts inline (so this branch is independent): only A stands at the left end, and
from that, the leftmost cell is never 2. All helpers are private.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem le_context : Targets.CReadsOneContext := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    intro hC h1
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [init] at hC
  | succ k ih =>
    intro hC h1
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hdr : Reachable d := ⟨k, hk⟩
      rcases enterC d c hn hC with hB | hCprev
      · rcases hB with ⟨hBst, h2⟩
        have hl : d.leftSym = s1 := bLeftIsOne d hdr hBst
        exact (enterC_fromB d c hn hBst h2 hl).2
      · rcases hCprev with ⟨hCst, h1prev⟩
        have hctx : d.left.take 2 = [s2, s1] := ih d hk hCst h1prev
        rcases d with ⟨q, l, x, r⟩
        simp only at hctx hCst h1prev
        subst q; subst x
        cases l with
        | nil => simp at hctx
        | cons a l' =>
          cases l' with
          | nil => simp at hctx
          | cons b l'' =>
            simp at hctx
            rcases hctx with ⟨rfl, rfl⟩
            rw [cStep_fromOne] at hn
            simp only [Option.some.injEq] at hn
            subst c
            simp at h1

private theorem le_cNever : Targets.CNeverAtLeftEnd := by
  intro c hc hC
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [init] at hC
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hdr : Reachable d := ⟨k, hk⟩
      intro hcleft
      rcases enterC d c hn hC with hB | hCprev
      · rcases hB with ⟨hBst, h2⟩
        have hdl : d.leftSym = s1 := bLeftIsOne d hdr hBst
        rcases d with ⟨q, l, x, r⟩
        simp only at hBst h2 hdl
        subst q; subst x
        cases l with
        | nil => simp [Config.leftSym] at hdl
        | cons a l' =>
          cases r with
          | nil => simp [step, coyote, move] at hn; subst c; simp at hcleft
          | cons b r' => simp [step, coyote, move] at hn; subst c; simp at hcleft
      · rcases hCprev with ⟨hCst, h1prev⟩
        have hctx : d.left.take 2 = [s2, s1] := le_context d hdr hCst h1prev
        rcases d with ⟨q, l, x, r⟩
        simp only at hCst h1prev hctx
        subst q; subst x
        cases l with
        | nil => simp at hctx
        | cons a l' =>
          cases l' with
          | nil => simp at hctx
          | cons b l'' =>
            simp at hctx
            rcases hctx with ⟨rfl, rfl⟩
            rw [cStep_fromOne] at hn
            simp only [Option.some.injEq] at hn
            subst c
            simp at hcleft

private theorem le_onlyA : Targets.OnlyAAtLeftEnd := by
  intro c hc hleft
  cases hst : c.state with
  | A => rfl
  | B =>
    have hb : c.leftSym = s1 := bLeftIsOne c hc hst
    simp [Config.leftSym, hleft] at hb
  | C =>
    have hcne : c.left ≠ [] := le_cNever c hc hst
    exact (hcne hleft).elim

@[simp] private theorem le_getLastD_default : ∀ (l : List Sym) (a b : Sym), l ≠ [] →
    l.getLast?.getD a = l.getLast?.getD b
  | [], _, _, h => by contradiction
  | x :: [], _, _, _ => by simp
  | x :: y :: ys, a, b, _ => by
    simpa using le_getLastD_default (y :: ys) a b (by simp)

@[simp] private theorem le_getLastD_cons_eq (x : Sym) (xs : List Sym) (a : Sym) :
    (x :: xs).getLast?.getD a = xs.getLast?.getD x := by
  cases xs with
  | nil => simp
  | cons y ys => exact le_getLastD_default (y :: ys) a x (by simp)

theorem LeftEndNeverTwo : Targets.LeftEndNeverTwo := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hn
    subst c
    simp [init]
  | succ k ih =>
    rw [run_succ_last] at hn
    cases hk : run coyote k init with
    | none => simp [hk] at hn
    | some d =>
      simp only [hk, Option.bind_some] at hn
      have hdl : d.left.getLast?.getD d.head ≠ s2 := ih d hk
      have hOnly : d.left = [] → d.state = A := by
        intro h
        exact le_onlyA d ⟨k, hk⟩ h
      rcases d with ⟨q, l, x, r⟩
      cases q <;> cases x <;> cases l <;> cases r <;>
        simp [step, coyote, move] at hn ⊢ <;> subst hn <;> simp_all

end WilyCoyote.Solved