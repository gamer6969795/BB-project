import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-075 `CReadsOneContext`

Whenever state C reads a 1, the two cells to its left are `2, 1` (nearest first).
Proved by induction on the run length. A C reading 1 is entered either from B
reading 2 — where `enterC_fromB` (with `bLeftIsOne`) gives the context — or from
another C reading 1, which by the induction hypothesis had `2, 1` to its left and
therefore steps left onto the 2, reading 2 rather than 1.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem CReadsOneContext : Targets.CReadsOneContext := by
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
        -- d is C reading 1 with 2,1 to its left; its next step reads the 2,
        -- contradicting h1 (c reads 1).
        rcases d with ⟨q, l, x, r⟩
        simp only at hctx hCst h1prev
        subst q
        subst x
        cases l with
        | nil => simp at hctx
        | cons a l' =>
          cases l' with
          | nil => simp at hctx
          | cons b l'' =>
            simp at hctx
            rcases hctx with ⟨rfl, rfl⟩
            -- d is C reading 1 with 2,1 to its left, so its step is cStep_fromOne
            rw [cStep_fromOne] at hn
            simp only [Option.some.injEq] at hn
            subst c
            simp at h1

end WilyCoyote.Solved