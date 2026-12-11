import WilyCoyote.Machine
import WilyCoyote.Basic
/-!
# Checked by computation

Facts proved by letting the Lean kernel run the machine (`decide`).
No `native_decide`: these use no extra axioms.
-/
namespace WilyCoyote

/-- Wily Coyote does not halt in its first 10,000 steps. -/
theorem coyote_runs_10000 : (run coyote 10000 init).isSome = true := by decide +kernel

/-- Nor does the twin. -/
theorem twin_runs_10000 : (run twin 10000 init).isSome = true := by decide +kernel


/-- The exact configuration after 10,000 steps, matching the reference C simulator
(`tools/sim.c`): state C, head at cell -34, tape spanning cells -77 to 21. -/
def config10000 : Config :=
  ⟨.C, [.s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1],
   .s2,
   [.s0, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s1, .s2, .s2, .s1, .s1, .s1, .s2, .s2, .s2, .s1, .s2, .s2, .s2, .s2, .s2, .s1, .s1, .s2, .s2, .s1, .s1, .s2, .s2]⟩

/-- After 10,000 steps the machine is exactly in `config10000`. -/
theorem coyote_config_10000 : run coyote 10000 init = some config10000 := by decide +kernel

end WilyCoyote
