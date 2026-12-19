import Proofs.P256PointLoad.ARMCallCode

namespace Crypto.P256.PointAdd

open Crypto.P256.PointLoad.ARM64 (FieldOp)

abbrev Slot := Fin 15

structure Operation where
  kind : FieldOp
  dst : Slot
  left : Slot
  right : Slot
  deriving DecidableEq

/-- Slots 0–13 are the aligned local fields. Slot 14 denotes the
    read-only linked P-256 coefficient. -/
def schedule : List Operation :=
  [ ⟨.mul, 6, 0, 3⟩, ⟨.mul, 7, 1, 4⟩, ⟨.mul, 8, 2, 5⟩,
    ⟨.add, 9, 0, 1⟩, ⟨.add, 10, 3, 4⟩, ⟨.mul, 11, 9, 10⟩,
    ⟨.add, 9, 6, 7⟩, ⟨.sub, 10, 11, 9⟩, ⟨.add, 9, 1, 2⟩,
    ⟨.add, 1, 4, 5⟩, ⟨.mul, 4, 9, 1⟩, ⟨.add, 1, 7, 8⟩,
    ⟨.sub, 9, 4, 1⟩, ⟨.add, 1, 0, 2⟩, ⟨.add, 0, 3, 5⟩,
    ⟨.mul, 2, 1, 0⟩, ⟨.add, 0, 6, 8⟩, ⟨.sub, 1, 2, 0⟩,
    ⟨.mul, 0, 14, 8⟩, ⟨.sub, 2, 1, 0⟩, ⟨.add, 0, 2, 2⟩,
    ⟨.add, 3, 2, 0⟩, ⟨.sub, 0, 7, 3⟩, ⟨.add, 2, 7, 3⟩,
    ⟨.mul, 7, 14, 1⟩, ⟨.add, 1, 8, 8⟩, ⟨.add, 3, 1, 8⟩,
    ⟨.sub, 8, 7, 3⟩, ⟨.sub, 7, 8, 6⟩, ⟨.add, 8, 7, 7⟩,
    ⟨.add, 1, 8, 7⟩, ⟨.add, 7, 6, 6⟩, ⟨.add, 8, 7, 6⟩,
    ⟨.sub, 4, 8, 3⟩, ⟨.mul, 8, 9, 1⟩, ⟨.mul, 6, 4, 1⟩,
    ⟨.mul, 1, 2, 0⟩, ⟨.add, 7, 1, 6⟩, ⟨.mul, 1, 10, 2⟩,
    ⟨.sub, 6, 1, 8⟩, ⟨.mul, 1, 9, 0⟩, ⟨.mul, 0, 10, 4⟩,
    ⟨.add, 8, 1, 0⟩ ]

def inputs : List Slot := [0, 1, 2, 3, 4, 5, 14]

def readsInitialized : List Slot → List Operation → Bool
  | slots, [] => [6, 7, 8].all (· ∈ slots)
  | slots, op :: remaining =>
    (op.left ∈ slots) && (op.right ∈ slots) && (op.dst != 14) &&
      readsInitialized (op.dst :: slots) remaining

theorem all_reads_initialized : readsInitialized inputs schedule = true := by
  decide +kernel

theorem stores_disjoint :
    schedule.all (fun op => op.dst != op.left && op.dst != op.right) = true := by
  decide +kernel

end Crypto.P256.PointAdd
