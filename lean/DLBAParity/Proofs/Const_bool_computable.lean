import DLBAParity.Targets

theorem DLBAParity.Solved.Const_bool_computable :
    DLBAParity.Targets.Const_bool_computable := by
  intro b
  cases b with
  | false =>
      refine ⟨1, by decide, ?_⟩
      let M : DLBAParity.VarLen.VarDLBA 1 2 :=
        { δ := fun _ cell =>
            match cell with
            | .leftEnd => some (⟨0, by decide⟩, .leftEnd, .right)
            | .work a => some (⟨0, by decide⟩, .work a, .right)
            | .rightEnd => some (⟨0, by decide⟩, .rightEnd, .left) }
      refine ⟨M, ?_⟩
      intro n
      constructor
      · intro hhalt
        let c := DLBAParity.VarLen.input 1 n (by decide)
        let c' : DLBAParity.VarLen.VarConfig 1 (n + 2) 2 :=
          { state := ⟨0, by decide⟩
            head := ⟨2, by omega⟩
            tape := Function.update c.tape 0 (c.tape 0) }
        have hstep : DLBAParity.VarLen.step M c c' := by
          unfold DLBAParity.VarLen.step DLBAParity.VarLen.read
            DLBAParity.VarLen.workIndex DLBAParity.VarLen.move
          dsimp [M, c, c', DLBAParity.VarLen.input]
          simp
          rfl
        exact False.elim (hhalt ⟨c', hstep⟩)
      · intro hfalse
        cases hfalse
  | true =>
      refine ⟨1, by decide, ?_⟩
      let M : DLBAParity.VarLen.VarDLBA 1 2 :=
        { δ := fun _ _ => none }
      refine ⟨M, ?_⟩
      intro n
      constructor
      · intro _
        rfl
      · intro _
        simp [DLBAParity.VarLen.halts, DLBAParity.VarLen.step, M]
