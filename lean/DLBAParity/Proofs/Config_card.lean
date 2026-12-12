import DLBAParity.Targets

theorem DLBAParity.Solved.Config_card :
    DLBAParity.Targets.Config_card := by
  intro q k m
  have hcong : Fintype.card (DLBAParity.VarLen.VarConfig q k m)
      = Fintype.card (Fin q × Fin (k + 2) × (Fin k → Fin m)) :=
    Fintype.card_congr (DLBAParity.VarLen.configEquiv q k m)
  rw [hcong]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring
