import DLBAParity.Statements

/-!
# Fixed proof targets — DLBA parity project

Each statement below is exact. A proof has type `DLBAParity.Solved.<Target>`
in `lean/DLBAParity/Proofs/<Target>.lean`.

The main target DP-023 is `UniformParityHalting`: ONE fixed-state DLBA with
free tape length halts iff BB parity is ODD, for every n. DP-024 is the even
dual. Neither asserts a parity value.

Targets use `abbrev`; see Statements.lean.
No `sorry`, `axiom`, `native_decide`, `unsafe` or macros; standard axioms only.
-/
namespace DLBAParity.Targets

/-- DP-001 [proved]. A fixed-state DLBA with free tape length has at most
one successor configuration at every step. -/
abbrev Step_deterministic : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m) (c c₁ c₂ : DLBAParity.VarLen.VarConfig q k m),
    DLBAParity.VarLen.step M c c₁ → DLBAParity.VarLen.step M c c₂ → c₁ = c₂

/-- DP-002 [proved]. The variable-tape configuration space has exactly
`q · (k+2) · m^k` elements. -/
abbrev Config_card : Prop :=
  ∀ (q k m : Nat),
    Fintype.card (DLBAParity.VarLen.VarConfig q k m) = q * (k + 2) * m ^ k

/-- DP-003 [proved]. For a fixed tape length, halting is decidable. -/
abbrev Halts_decidable : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m) (c : DLBAParity.VarLen.VarConfig q k m),
    Nonempty (Decidable (DLBAParity.VarLen.halts M c))

/-- DP-004 [proved]. Runs of a fixed-state DLBA are deterministic. -/
abbrev Run_deterministic : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m) (c : DLBAParity.VarLen.VarConfig q k m)
    (t : Nat) (c₁ c₂ : DLBAParity.VarLen.VarConfig q k m),
    DLBAParity.VarLen.Run M c t c₁ → DLBAParity.VarLen.Run M c t c₂ → c₁ = c₂

/-- DP-005 [proved]. The halting configuration after a given number of steps is unique. -/
abbrev Runtime_unique : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m) (c : DLBAParity.VarLen.VarConfig q k m)
    (t : Nat) (c₁ c₂ : DLBAParity.VarLen.VarConfig q k m),
    DLBAParity.VarLen.Runtime M c t c₁ → DLBAParity.VarLen.Runtime M c t c₂ → c₁ = c₂

/-- DP-006 [proved]. Unary input puts the head on the first work cell. -/
abbrev Input_head_first_cell : Prop :=
  ∀ (q n : Nat) (hq : 0 < q), (DLBAParity.VarLen.input q n hq).head.val = 1

/-- DP-007 [proved]. Unary input has `n` ones followed by blanks. -/
abbrev Input_tape_unary : Prop :=
  ∀ (q n : Nat) (hq : 0 < q) (i : Fin (n + 2)),
    (DLBAParity.VarLen.input q n hq).tape i =
      (if i.val < n then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2))

/-- DP-008 [proved]. Reading an endmarker forces the written symbol to be that
endmarker and leaves the work tape unchanged. -/
abbrev Endmarker_write_preserved : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m)
    (c c' : DLBAParity.VarLen.VarConfig q k m),
    DLBAParity.VarLen.step M c c' →
      (DLBAParity.VarLen.read c = .leftEnd → c'.tape = c.tape) ∧
      (DLBAParity.VarLen.read c = .rightEnd → c'.tape = c.tape)

/-- DP-009 [proved]. Reading a work cell updates the tape at its work index. -/
abbrev Work_write_updates_tape : Prop :=
  ∀ (q k m : Nat) (M : DLBAParity.VarLen.VarDLBA q m)
    (c c' : DLBAParity.VarLen.VarConfig q k m) (a : Fin m),
    DLBAParity.VarLen.step M c c' → DLBAParity.VarLen.read c = .work a →
      ∃ b i, c'.tape = Function.update c.tape i b

/-- DP-010 [proved]. Every constant Boolean function is DLBA-computable. -/
abbrev Const_bool_computable : Prop :=
  ∀ b : Bool, DLBAParity.DLBAComputableBool (fun _ : Nat => b)

/-- DP-011 [open]. Exact (1,2) value 3. External-trust anchor. -/
abbrev BB_1_2_exact : Prop := DLBAParityCore.BB 1 2 = 3

/-- DP-012 [open]. Exact (2,2) value 19. External-trust anchor. -/
abbrev BB_2_2_exact : Prop := DLBAParityCore.BB 2 2 = 19

/-- DP-013 [open]. Exact (3,2) value 81. External-trust anchor. -/
abbrev BB_3_2_exact : Prop := DLBAParityCore.BB 3 2 = 81

/-- DP-014 [open]. Pin parity at (4,2). -/
abbrev BB_4_2_odd : Prop := DLBAParity.bbParity 4 = 1

/-- DP-015 [open]. Pin parity at (5,2). -/
abbrev BB_5_2_odd : Prop := DLBAParity.bbParity 5 = 1

/-- DP-016 [open]. Pin parity at (6,2). -/
abbrev BB_6_2_odd : Prop := DLBAParity.bbParity 6 = 1

/-- DP-017 [open]. Pin parity at (7,2). -/
abbrev BB_7_2_odd : Prop := DLBAParity.bbParity 7 = 1

/-- DP-018 [open]. Pin parity at (8,2). -/
abbrev BB_8_2_odd : Prop := DLBAParity.bbParity 8 = 1

/-- DP-019 [open]. Parity is eventually constant, either polarity. -/
abbrev Eventually_constant_parity : Prop := DLBAParity.EventuallyConstantParity

/-- DP-020 [open]. DLBA computability is closed under Boolean negation. -/
abbrev Bool_not_computable : Prop :=
  ∀ f : Nat → Bool, DLBAParity.DLBAComputableBool f →
    DLBAParity.DLBAComputableBool (fun n => ! f n)

/-- DP-021 [proved]. Constant oddness suffices for the single-machine detector. -/
abbrev Uniform_constant_odd_route : Prop :=
  DLBAParity.ConstantOne → DLBAParity.SingleMachineParityHalting

/-- DP-022 [open]. Eventual constancy of parity suffices for a single machine. -/
abbrev Eventually_constant_parity_route : Prop :=
  DLBAParity.EventuallyConstantParity → DLBAParity.SingleMachineParityHalting

/-- DP-023 [MAIN, open]. A single fixed-state DLBA halts iff BB parity is odd. -/
abbrev UniformParityHalting : Prop := DLBAParity.SingleMachineParityHalting

/-- DP-024 [open]. Even-polarity dual of the main target. -/
abbrev UniformEvenParityHalting : Prop := DLBAParity.UniformEvenParityHalting

/-- DP-025 [open]. Every eventually constant Boolean function is DLBA-computable. -/
abbrev Eventually_constant_bool_computable : Prop :=
  ∀ f : Nat → Bool, (∃ N b, ∀ n ≥ N, f n = b) → DLBAParity.DLBAComputableBool f

end DLBAParity.Targets
