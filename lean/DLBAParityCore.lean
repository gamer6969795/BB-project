import DLBA

/-!
# Canonical DLBA core under project-facing names

This facade is intentionally OUTSIDE `DLBAParity/`. It exposes the verified
canonical core under neutral names so the project folder remains clean.
-/
namespace DLBAParityCore

/-- Fixed-state deterministic machine with permanent endmarkers. -/
abbrev Machine (n m : Nat) := DLBA n m

/-- Movement alphabet: left and right only. -/
abbrev Direction := Dir

/-- Canonical busy beaver value used for exact anchors. -/
noncomputable abbrev BB (n m : Nat) := BB_DLBA n m

end DLBAParityCore
