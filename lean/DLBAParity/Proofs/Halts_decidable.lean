import DLBAParity.Targets

theorem DLBAParity.Solved.Halts_decidable :
    DLBAParity.Targets.Halts_decidable := by
  intro q k m M c
  exact ⟨inferInstance⟩
