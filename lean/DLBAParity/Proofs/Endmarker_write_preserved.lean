import DLBAParity.Targets

theorem DLBAParity.Solved.Endmarker_write_preserved :
    DLBAParity.Targets.Endmarker_write_preserved := by
  intro q k m M c c' hst
  constructor
  · intro hread
    unfold DLBAParity.VarLen.step at hst
    generalize ho : M.δ c.state (DLBAParity.VarLen.read c) = o at hst
    cases o with
    | none => exact False.elim hst
    | some x =>
      rcases x with ⟨q', s', d⟩
      rw [hread] at hst
      exact hst.2.2.2
  · intro hread
    unfold DLBAParity.VarLen.step at hst
    generalize ho : M.δ c.state (DLBAParity.VarLen.read c) = o at hst
    cases o with
    | none => exact False.elim hst
    | some x =>
      rcases x with ⟨q', s', d⟩
      rw [hread] at hst
      exact hst.2.2.2
