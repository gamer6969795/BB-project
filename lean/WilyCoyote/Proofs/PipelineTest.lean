import WilyCoyote.Machine
/-! Temporary file to test the proof pipeline. Not a target. -/
namespace WilyCoyote.Solved
theorem pipelineTest : step coyote init = some ⟨.B, [.s1], .s0, []⟩ := by decide
end WilyCoyote.Solved
