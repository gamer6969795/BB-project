import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-034 `CRunsShort`

Whenever state C reads a 1, the cell to its left is a 2. Proved by induction on
run length. A C reading 1 is entered either from B reading 2 — `enterC_fromB`
with `bLeftIsOne` puts a 2 immediately to its left — or from another C reading 1,
which by the induction hypothesis had a 2 to its left and hence steps onto that 2,
reading 2 (so it is not a C reading 1 in the first place).

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem CRunsShort : Targets.CRunsShort := by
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
        have hctx : c.left.take 2 = [s2, s1] := (enterC_fromB d c hn hBst h2 hl).2
        rcases c with ⟨q, l, x, r⟩
        simp only at hctx ⊢
        cases l with
        | nil => simp at hctx
        | cons a l' =>
          cases l' with
          | nil => simp at hctx
          | cons b l'' =>
            simp at hctx
            rcases hctx with ⟨rfl, rfl⟩
            simp [Config.leftSym]
      · rcases hCprev with ⟨hCst, h1prev⟩
        have hl2 : d.leftSym = s2 := ih d hk hCst h1prev
        rcases d with ⟨q, l, x, r⟩
        simp only at hl2 hCst h1prev
        subst q
        subst x
        cases l with
        | nil => simp [Config.leftSym] at hl2
        | cons a l' =>
          simp [Config.leftSym] at hl2
          subst a
          simp [step, coyote, move] at hn
          subst c
          simp at h1

end WilyCoyote.Solved