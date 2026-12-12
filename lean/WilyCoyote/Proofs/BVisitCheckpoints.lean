import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Three-step and four-step checkpoint rewrites for isolated B-visits. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_visit_11 (l : List Sym) (u : List Sym) :
    run coyote 3 ⟨B, l, s1, s1 :: u⟩ = some ⟨B, s1 :: l, s2, u⟩ := by
  rfl

theorem b_visit_12 (l : List Sym) (u : List Sym) :
    run coyote 3 ⟨B, l, s1, s2 :: u⟩ = some ⟨B, s1 :: l, s1, u⟩ := by
  rfl

theorem b_visit_21 (l : List Sym) (u : List Sym) :
    run coyote 4 ⟨B, l, s2, s1 :: u⟩ =
      some ⟨B, s1 :: s2 :: l, u.headD s0, u.tail⟩ := by
  cases u <;> simp [run, step, coyote, move]
end WilyCoyote.Solved
