/-!
# Wily Coyote: the machine

BB(3,3) holdout #531, `1RB2LA1LA_2LA0RA2RC_---0LC2RA` in standard text format,
and its equivalent twin #532, `1RB2LA1LA_2LA0RA2RC_---1RB2RA`.

Everything here uses core Lean only (no Mathlib), so it builds in seconds.
-/
namespace WilyCoyote

/-- Tape symbols. -/
inductive Sym | s0 | s1 | s2
  deriving DecidableEq, Repr, Inhabited

/-- Machine states. -/
inductive St | A | B | C
  deriving DecidableEq, Repr, Inhabited

inductive Dir | L | R
  deriving DecidableEq, Repr

/-- One transition: symbol to write, direction to move, next state. -/
structure Rule where
  write : Sym
  dir : Dir
  next : St
  deriving DecidableEq, Repr

/-- A transition table. `none` is the halting (undefined) transition. -/
abbrev Table := St → Sym → Option Rule

open Sym St Dir in
/-- Wily Coyote, holdout #531: `1RB2LA1LA_2LA0RA2RC_---0LC2RA`. -/
def coyote : Table
  | A, s0 => some ⟨s1, R, B⟩ | A, s1 => some ⟨s2, L, A⟩ | A, s2 => some ⟨s1, L, A⟩
  | B, s0 => some ⟨s2, L, A⟩ | B, s1 => some ⟨s0, R, A⟩ | B, s2 => some ⟨s2, R, C⟩
  | C, s0 => none            | C, s1 => some ⟨s0, L, C⟩ | C, s2 => some ⟨s2, R, A⟩

open Sym St Dir in
/-- The twin, holdout #532: `1RB2LA1LA_2LA0RA2RC_---1RB2RA`. -/
def twin : Table
  | A, s0 => some ⟨s1, R, B⟩ | A, s1 => some ⟨s2, L, A⟩ | A, s2 => some ⟨s1, L, A⟩
  | B, s0 => some ⟨s2, L, A⟩ | B, s1 => some ⟨s0, R, A⟩ | B, s2 => some ⟨s2, R, C⟩
  | C, s0 => none            | C, s1 => some ⟨s1, R, B⟩ | C, s2 => some ⟨s2, R, A⟩

/-- A configuration. `left` lists the cells left of the head, nearest first;
`right` lists the cells right of the head, nearest first. Cells beyond the lists are 0. -/
structure Config where
  state : St
  left : List Sym
  head : Sym
  right : List Sym
  deriving DecidableEq, Repr

/-- The cell just left of the head (0 if unvisited). -/
def Config.leftSym (c : Config) : Sym := c.left.headD .s0
/-- The cell just right of the head (0 if unvisited). -/
def Config.rightSym (c : Config) : Sym := c.right.headD .s0

/-- The blank-tape start: state A, every cell 0. -/
def init : Config := ⟨.A, [], .s0, []⟩

/-- Move the head one cell after writing `w` under it. -/
def move (c : Config) (w : Sym) (d : Dir) (q : St) : Config :=
  match d with
  | .L => match c.left with
    | [] => ⟨q, [], .s0, w :: c.right⟩
    | x :: l => ⟨q, l, x, w :: c.right⟩
  | .R => match c.right with
    | [] => ⟨q, w :: c.left, .s0, []⟩
    | x :: r => ⟨q, w :: c.left, x, r⟩

/-- One step of table `M`; `none` means the machine halts on this step. -/
def step (M : Table) (c : Config) : Option Config :=
  (M c.state c.head).map fun r => move c r.write r.dir r.next

/-- Run `n` steps; `none` if the machine halted within them. -/
def run (M : Table) : Nat → Config → Option Config
  | 0, c => some c
  | n + 1, c => (step M c).bind (run M n)

/-- `M` halts from the blank tape. -/
def Halts (M : Table) : Prop := ∃ n, run M n init = none

end WilyCoyote
