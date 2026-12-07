import Proofs.P256PointLoad.ARMCallCode

namespace Crypto.P256.PointDouble

open Crypto.P256.PointLoad.ARM64 (FieldOp)

abbrev Slot := Fin 11

structure Operation where
  kind : FieldOp
  dst : Slot
  left : Slot
  right : Slot
  deriving DecidableEq

/-- Slots 0–9 are the aligned local fields. Slot 10 denotes the linked
    P-256 coefficient, which is read-only. -/
def schedule : List Operation :=
  [ ⟨.mul, 3, 0, 0⟩, ⟨.mul, 4, 1, 1⟩, ⟨.mul, 5, 2, 2⟩,
    ⟨.mul, 6, 0, 1⟩, ⟨.add, 6, 6, 6⟩, ⟨.mul, 9, 0, 2⟩,
    ⟨.add, 9, 9, 9⟩, ⟨.mul, 8, 10, 5⟩, ⟨.sub, 8, 8, 9⟩,
    ⟨.add, 7, 8, 8⟩, ⟨.add, 8, 7, 8⟩, ⟨.sub, 7, 4, 8⟩,
    ⟨.add, 8, 4, 8⟩, ⟨.mul, 8, 7, 8⟩, ⟨.mul, 7, 7, 6⟩,
    ⟨.add, 6, 5, 5⟩, ⟨.add, 5, 5, 6⟩, ⟨.mul, 9, 10, 9⟩,
    ⟨.sub, 9, 9, 5⟩, ⟨.sub, 9, 9, 3⟩, ⟨.add, 6, 9, 9⟩,
    ⟨.add, 9, 9, 6⟩, ⟨.add, 6, 3, 3⟩, ⟨.add, 3, 6, 3⟩,
    ⟨.sub, 3, 3, 5⟩, ⟨.mul, 3, 3, 9⟩, ⟨.add, 8, 8, 3⟩,
    ⟨.mul, 3, 1, 2⟩, ⟨.add, 3, 3, 3⟩, ⟨.mul, 9, 3, 9⟩,
    ⟨.sub, 7, 7, 9⟩, ⟨.mul, 9, 3, 4⟩, ⟨.add, 9, 9, 9⟩,
    ⟨.add, 9, 9, 9⟩ ]

def inputs : List Slot := [0, 1, 2, 10]

def readsInitialized : List Slot → List Operation → Bool
  | slots, [] => [7, 8, 9].all (· ∈ slots)
  | slots, op :: remaining =>
    (op.left ∈ slots) && (op.right ∈ slots) && (op.dst != 10) &&
      readsInitialized (op.dst :: slots) remaining

theorem all_reads_initialized : readsInitialized inputs schedule = true := by
  decide +kernel

end Crypto.P256.PointDouble
