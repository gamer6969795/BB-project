import DLBAParity.Targets

/-- If the parity were constantly odd, the single-machine detector is trivial:
 * q=1, one immediate-halting machine, which works on every tape length.
 * This proves ONLY the implication; it does not assert constant oddness. -/
theorem DLBAParity.Solved.Uniform_constant_odd_route :
    DLBAParity.Targets.Uniform_constant_odd_route := by
  intro hconst
  refine ⟨1, by decide, ?_⟩
  let M : DLBAParity.VarLen.VarDLBA 1 2 := { δ := fun _q _c => none }
  refine ⟨M, ?_⟩
  intro n
  constructor
  · intro _hhalt
    exact hconst n
  · intro _hodd
    simp [DLBAParity.VarLen.halts, DLBAParity.VarLen.step, M]
