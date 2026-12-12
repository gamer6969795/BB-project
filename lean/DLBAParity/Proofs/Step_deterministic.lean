import DLBAParity.Targets

theorem DLBAParity.Solved.Step_deterministic :
    DLBAParity.Targets.Step_deterministic := by
  intro q k m M c c₁ c₂ h₁ h₂
  unfold DLBAParity.VarLen.step at h₁ h₂
  generalize ho : M.δ c.state (DLBAParity.VarLen.read c) = o at h₁ h₂
  cases o with
  | none => exact False.elim h₁
  | some x =>
    rcases x with ⟨q', s', d⟩
    have hst : c₁.state = c₂.state := h₁.1.trans h₂.1.symm
    have hm₁ : DLBAParity.VarLen.move c.head d = some c₁.head := h₁.2.1
    have hm₂ : DLBAParity.VarLen.move c.head d = some c₂.head := h₂.2.1
    have hhead : c₁.head = c₂.head := Option.some.inj (hm₁.symm.trans hm₂)
    generalize hr : DLBAParity.VarLen.read c = rc at h₁ h₂
    cases rc with
    | leftEnd =>
      have ht : c₁.tape = c₂.tape := (h₁.2.2.2).trans (h₂.2.2.2).symm
      calc
        c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl
    | rightEnd =>
      have ht : c₁.tape = c₂.tape := (h₁.2.2.2).trans (h₂.2.2.2).symm
      calc
        c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl
    | work a =>
      rcases h₁.2.2 with ⟨b₁, hs₁, i₁, hw₁, ht₁⟩
      rcases h₂.2.2 with ⟨b₂, hs₂, i₂, hw₂, ht₂⟩
      have hb : b₁ = b₂ := Cell.work.inj (hs₁.symm.trans hs₂)
      have hi : i₁ = i₂ := Option.some.inj (hw₁.symm.trans hw₂)
      have ht : c₁.tape = c₂.tape := by rw [ht₁, ht₂, hi, hb]
      calc
        c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl
