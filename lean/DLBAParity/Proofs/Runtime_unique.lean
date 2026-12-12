import DLBAParity.Targets
import DLBAParity.Proofs.Run_deterministic

theorem DLBAParity.Solved.Runtime_unique :
    DLBAParity.Targets.Runtime_unique := by
  intro q k m M c t c₁ c₂ h₁ h₂
  exact DLBAParity.Solved.Run_deterministic q k m M c t c₁ c₂ h₁.1 h₂.1
