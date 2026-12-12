import DLBAParity.Targets

theorem DLBAParity.Solved.Work_write_updates_tape :
    DLBAParity.Targets.Work_write_updates_tape := by
  intro q k m M c c' a hst hread
  unfold DLBAParity.VarLen.step at hst
  generalize ho : M.δ c.state (DLBAParity.VarLen.read c) = o at hst
  cases o with
  | none => exact False.elim hst
  | some x =>
    rcases x with ⟨q', s', d⟩
    rw [hread] at hst
    rcases hst.2.2 with ⟨b, hs, i, hi, ht⟩
    exact ⟨b, i, ht⟩
