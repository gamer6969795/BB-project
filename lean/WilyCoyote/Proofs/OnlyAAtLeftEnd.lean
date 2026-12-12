import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-073 `OnlyAAtLeftEnd`

Only state A ever stands on the leftmost visited cell. At that cell a reachable B
is impossible because entering B always leaves a 1 just to the head's left, and C
is impossible by the C-never-at-left-end invariant. Both helpers are inlined so
this branch is self-contained.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem cContext : Targets.CReadsOneContext := by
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

private theorem cNever : Targets.CNeverAtLeftEnd := by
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
        have hctx : d.left.take 2 = [s2, s1] := cContext d hdr hCst h1prev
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

theorem OnlyAAtLeftEnd : Targets.OnlyAAtLeftEnd := by
  intro c hc hleft
  cases hst : c.state with
  | A => rfl
  | B =>
    have hb : c.leftSym = s1 := bLeftIsOne c hc hst
    simp [Config.leftSym, hleft] at hb
  | C =>
    have hcne : c.left ≠ [] := cNever c hc hst
    exact (hcne hleft).elim

end WilyCoyote.Solved