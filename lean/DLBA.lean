import Mathlib

/-!
# Canonical DLBA model

- states are `Fin n`; a `δ` entry of `none` halts (no separate halt state);
- work alphabet is `Fin m` with `0` = blank;
- the tape has `n` work cells plus two permanent endmarkers, so head
  positions are `Fin (n + 2)`;
- head movement is `{left, right}` only; an off-tape move has no successor;
- `init` is the blank tape with the head on the first work cell, state `0`;
- `BB_DLBA n m` is the supremum of least halting times, or `0` when no
  machine halts or the size is degenerate.

`Config` is a product `Fin n × Fin (n + 2) × (Fin n → Fin m)`; the
configuration space carries no direction data.
-/

open Function
open Classical

-- §1 Core types ----------------------------------------------------------------

/-- Tape symbols: fixed endmarkers plus work symbols. -/
inductive Cell (Γ : Type) : Type
  | leftEnd : Cell Γ
  | work    : Γ → Cell Γ
  | rightEnd : Cell Γ
  deriving DecidableEq, Fintype

/-- Head movement: left or right only. -/
inductive Dir : Type
  | left | right
  deriving DecidableEq

instance instFintypeDir : Fintype Dir where
  elems : Finset Dir := {Dir.left, Dir.right}
  complete := by
    intro d
    cases d <;> simp

/-- A configuration: state, head position, work tape. -/
structure Config (n m : ℕ) : Type where
  state : Fin n
  head  : Fin (n + 2)
  tape  : Fin n → Fin m
  deriving DecidableEq

/-- `Config n m` as a product, used for the `Fintype` instance and cardinality. -/
def configEquiv (n m : ℕ) :
    Config n m ≃ (Fin n × Fin (n + 2) × (Fin n → Fin m)) where
  toFun c := (c.state, c.head, c.tape)
  invFun p := { state := p.1, head := p.2.1, tape := p.2.2 }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance instFintypeConfig (n m : ℕ) : Fintype (Config n m) :=
  Fintype.ofEquiv _ (configEquiv n m).symm

/-- Work-tape index of a head position, if the head is on a work cell. -/
def workIndex {n : ℕ} (i : Fin (n + 2)) : Option (Fin n) :=
  if h : 1 ≤ i.val ∧ i.val ≤ n then
    some ⟨i.val - 1, by omega⟩
  else none

/-- Read the cell under the head. -/
def read {n m : ℕ} (c : Config n m) : Cell (Fin m) :=
  match workIndex c.head with
  | some i => .work (c.tape i)
  | none   => if c.head.val = 0 then .leftEnd else .rightEnd

-- §2 The machine and the step relation ------------------------------------------

/-- A deterministic linear-bounded automaton with `n` states and `m` work symbols.
Every function `δ` is storable; an inconsistent entry simply yields no successor. -/
structure DLBA (n m : ℕ) : Type where
  δ : Fin n → Cell (Fin m) → Option (Fin n × Cell (Fin m) × Dir)
  deriving Fintype

/-- Move the head, returning `none` if the move would leave the tape. -/
def move {n : ℕ} (i : Fin (n + 2)) (d : Dir) : Option (Fin (n + 2)) :=
  match d with
  | .left  => if h : 1 ≤ i.val then some ⟨i.val - 1, by omega⟩ else none
  | .right => if h : i.val ≤ n then some ⟨i.val + 1, by omega⟩ else none

/-- One step: the `δ` entry determines state, write and move. Endmarker reads
require the written symbol to be that endmarker; work-cell reads update the tape
at `workIndex`. -/
def Step {n m : ℕ} (M : DLBA n m) (c c' : Config n m) : Prop :=
  match M.δ c.state (read c) with
  | none => False
  | some (q', s', d) =>
      c'.state = q' ∧
      move c.head d = some c'.head ∧
      match read c with
      | .leftEnd  => s' = .leftEnd  ∧ c'.tape = c.tape
      | .rightEnd => s' = .rightEnd ∧ c'.tape = c.tape
      | .work _a   => ∃ b, s' = .work b ∧
                       ∃ i, workIndex c.head = some i ∧
                            c'.tape = Function.update c.tape i b

/-- `Step` is decidable. -/
instance stepDecidable {n m : ℕ} (M : DLBA n m) (c c' : Config n m) :
    Decidable (Step M c c') := by
  unfold Step
  generalize ho : M.δ c.state (read c) = o
  cases o with
  | none => infer_instance
  | some x =>
    rcases x with ⟨q', s', d⟩
    haveI : Decidable (match read c with
        | .leftEnd  => s' = .leftEnd  ∧ c'.tape = c.tape
        | .rightEnd => s' = .rightEnd ∧ c'.tape = c.tape
        | .work _a   => ∃ b, s' = .work b ∧
                         ∃ i, workIndex c.head = some i ∧
                              c'.tape = Function.update c.tape i b) := by
      generalize hr : read c = rc
      cases rc <;> infer_instance
    infer_instance

/-- A configuration is halting iff it has no successor. -/
def Halts {n m : ℕ} (M : DLBA n m) (c : Config n m) : Prop :=
  ¬ ∃ c', Step M c c'

/-- `Halts` is decidable via the `Fintype` structure of `Config n m`. -/
instance haltsDecidable {n m : ℕ} (M : DLBA n m) (c : Config n m) : Decidable (Halts M c) :=
  show Decidable (¬ ∃ c', Step M c c') from inferInstance

/-- `Step` is deterministic: at most one successor. -/
lemma step_det {n m : ℕ} (M : DLBA n m) {c c₁ c₂ : Config n m}
    (h₁ : Step M c c₁) (h₂ : Step M c c₂) : c₁ = c₂ := by
  unfold Step at h₁ h₂
  generalize ho : M.δ c.state (read c) = o at h₁ h₂
  cases o with
  | none => exact False.elim h₁
  | some x =>
    rcases x with ⟨q', s', d⟩
    have hst : c₁.state = c₂.state := h₁.1.trans h₂.1.symm
    have hm₁ : move c.head d = some c₁.head := h₁.2.1
    have hm₂ : move c.head d = some c₂.head := h₂.2.1
    have hhead : c₁.head = c₂.head := Option.some.inj (hm₁.symm.trans hm₂)
    generalize hr : read c = rc at h₁ h₂
    cases rc with
    | leftEnd =>
      have ht : c₁.tape = c₂.tape := (h₁.2.2.2).trans (h₂.2.2.2).symm
      calc c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl
    | rightEnd =>
      have ht : c₁.tape = c₂.tape := (h₁.2.2.2).trans (h₂.2.2.2).symm
      calc c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl
    | work a =>
      rcases h₁.2.2 with ⟨b₁, hs₁, i₁, hw₁, ht₁⟩
      rcases h₂.2.2 with ⟨b₂, hs₂, i₂, hw₂, ht₂⟩
      have hb : b₁ = b₂ := Cell.work.inj (hs₁.symm.trans hs₂)
      have hi : i₁ = i₂ := Option.some.inj (hw₁.symm.trans hw₂)
      have ht : c₁.tape = c₂.tape := by rw [ht₁, ht₂, hi, hb]
      calc c₁ = ⟨c₁.state, c₁.head, c₁.tape⟩ := rfl
        _ = ⟨c₂.state, c₂.head, c₂.tape⟩ := by rw [hst, hhead, ht]
        _ = c₂ := rfl

-- §3 Runs and busy beaver --------------------------------------------------------

/-- `Run M c t c'`: starting at `c`, the machine reaches `c'` in `t` steps. -/
inductive Run {n m : ℕ} (M : DLBA n m) : Config n m → ℕ → Config n m → Prop
  | zero (c) : Run M c 0 c
  | succ {c c' c'' t} : Step M c c' → Run M c' t c'' → Run M c (t + 1) c''

/-- `Runtime M c t`: the machine halts after exactly `t` steps from `c`. -/
def Runtime {n m : ℕ} (M : DLBA n m) (c : Config n m) (t : ℕ) : Prop :=
  ∃ c', Run M c t c' ∧ Halts M c'

/-- Blank tape of length `n`, head on the first work cell, state `0`. -/
def init {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : Config n m where
  state := ⟨0, hn⟩
  head  := ⟨1, by omega⟩
  tape  := fun _ => ⟨0, hm⟩

/-- Number of configurations of a DLBA with `n` states, `m` symbols, `n` work cells. -/
def numConfigs (n m : ℕ) : ℕ := n * (n + 2) * m ^ n

/-- The busy beaver: supremum of least halting times, or `0` for non-halting
machines and degenerate sizes. -/
noncomputable def BB_DLBA (n m : ℕ) : ℕ :=
  if h : 0 < n ∧ 0 < m then
    (Finset.univ : Finset (DLBA n m)).sup (fun M =>
      if h' : ∃ t, Runtime M (init h.1 h.2) t then Nat.find h' else 0)
  else 0

/-- `|Config n m| = n · (n+2) · mⁿ`. -/
lemma card_config (n m : ℕ) : Fintype.card (Config n m) = numConfigs n m := by
  have hcong : Fintype.card (Config n m)
      = Fintype.card (Fin n × Fin (n + 2) × (Fin n → Fin m)) :=
    Fintype.card_congr (configEquiv n m)
  rw [hcong]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, numConfigs]
  ring

-- §4 The storable-invalid convention, kernel-checked ------------------------------

/-- A storable table whose work-cell entry writes `.leftEnd`: an inconsistent
write, so that entry yields no successor. The machine remains storable. -/
def M_invalid_demo : DLBA 1 1 where
  δ := fun _ cell =>
    match cell with
    | .leftEnd => none
    | .work a => some (⟨0, by decide⟩, .leftEnd, Dir.right)
    | .rightEnd => none

/-- The storable-invalid table halts at time `0` from `init`. -/
theorem demo_invalid_halts0 :
    Runtime M_invalid_demo (init (by decide) (by decide)) 0 :=
  ⟨_, Run.zero _, by decide⟩
