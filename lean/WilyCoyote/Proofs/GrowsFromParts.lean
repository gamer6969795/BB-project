import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# WC-100 `GrowsFromParts`

Bridge: if the machine never halts and the right end satisfies the logarithmic
lower bound, the right end grows without bound.

We relate `run` to the position-tracking `runP` by induction, so a non-halting
run of length `n = 2^(N+2)` gives an `At n c p`. The lower bound then says
`(N+2 : Int) ≤ c.hiCell p + 1`, hence `N ≤ c.hiCell p`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem stepP_of_step (c d : Config) (p : Int) (h : step coyote c = some d) :
    ∃ p', stepP (c, p) = some (d, p') := by
  rcases c with ⟨q, l, x, r⟩
  cases q <;> cases x <;> simp [step, stepP, move, coyote] at h ⊢ <;> assumption

private theorem bind_some_inv {α β : Type} (o : Option α) (f : α → Option β) (b : β)
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem runP_of_run : ∀ n (c d : Config) (p : Int),
    run coyote n c = some d → ∃ p', runP n (c, p) = some (d, p') := by
  intro n
  induction n with
  | zero => intro c d p h; simp only [run, Option.some.injEq] at h; subst d; exact ⟨p, rfl⟩
  | succ n ih =>
    intro c d p h
    change (step coyote c).bind (run coyote n) = some d at h
    obtain ⟨e, hs, hne⟩ := bind_some_inv (step coyote c) (run coyote n) d h
    obtain ⟨p1, hp1⟩ := stepP_of_step c e p hs
    obtain ⟨pd, hpd⟩ := ih e d p1 hne
    exact ⟨pd, by simp [runP, hp1, hpd]⟩

theorem GrowsFromParts : Targets.GrowsFromParts := by
  intro hGoal hLog N
  let n := 2 ^ (N + 2)
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ N + 2 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    simpa [n] using hpow
  have hrun : run coyote n init ≠ none := by
    intro hnone
    exact hGoal ⟨n, hnone⟩
  obtain ⟨c, hc⟩ : ∃ c, run coyote n init = some c := by
    cases hr : run coyote n init with
    | none => exact (hrun hr).elim
    | some c => exact ⟨c, rfl⟩
  obtain ⟨p, hp⟩ := runP_of_run n init c 0 hc
  have hAt : At n c p := hp
  have hbound := hLog n c p hAt hn2
  have hlog : Nat.log2 n = N + 2 := by simp [n]
  rw [hlog] at hbound
  exact ⟨n, c, p, hAt, by omega⟩

end WilyCoyote.Solved