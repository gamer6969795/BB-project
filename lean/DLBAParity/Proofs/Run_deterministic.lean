import DLBAParity.Targets
import DLBAParity.Proofs.Step_deterministic

theorem DLBAParity.Solved.Run_deterministic :
    DLBAParity.Targets.Run_deterministic := by
  intro q k m M c t
  induction t generalizing c with
  | zero =>
      intro c₁ c₂ h₁ h₂
      cases h₁
      cases h₂
      rfl
  | succ t ih =>
      intro c₁ c₂ h₁ h₂
      cases h₁ with
      | succ hst₁ hr₁ =>
        cases h₂ with
        | succ hst₂ hr₂ =>
          have hmid := DLBAParity.Solved.Step_deterministic q k m M c _ _ hst₁ hst₂
          cases hmid
          exact ih _ _ _ hr₁ hr₂
