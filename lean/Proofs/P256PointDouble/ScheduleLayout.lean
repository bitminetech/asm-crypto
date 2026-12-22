import Proofs.P256PointLoad.ARMCallCode

namespace Crypto.P256.PointDouble

open Crypto.P256.PointLoad.ARM64 (FieldOp)

abbrev Slot := Fin 10

structure Operation where
  kind : FieldOp
  dst : Slot
  left : Slot
  right : Slot
  deriving DecidableEq

/-- Nine local cells and one read-only coefficient cell. -/
def schedule : List Operation :=
  [ ⟨.mul, 6, 0, 0⟩, ⟨.mul, 8, 1, 1⟩, ⟨.mul, 7, 2, 2⟩,
    ⟨.mul, 3, 0, 1⟩, ⟨.add, 4, 3, 3⟩, ⟨.mul, 3, 0, 2⟩,
    ⟨.mul, 0, 1, 2⟩, ⟨.add, 1, 0, 0⟩, ⟨.add, 0, 3, 3⟩,
    ⟨.mul, 2, 9, 7⟩, ⟨.sub, 3, 2, 0⟩, ⟨.add, 2, 3, 3⟩,
    ⟨.add, 5, 2, 3⟩, ⟨.sub, 2, 8, 5⟩, ⟨.add, 3, 8, 5⟩,
    ⟨.mul, 5, 2, 3⟩, ⟨.mul, 3, 2, 4⟩, ⟨.add, 2, 7, 7⟩,
    ⟨.add, 4, 7, 2⟩, ⟨.mul, 7, 9, 0⟩, ⟨.sub, 0, 7, 4⟩,
    ⟨.sub, 7, 0, 6⟩, ⟨.add, 0, 7, 7⟩, ⟨.add, 2, 7, 0⟩,
    ⟨.add, 7, 6, 6⟩, ⟨.add, 0, 7, 6⟩, ⟨.sub, 6, 0, 4⟩,
    ⟨.mul, 0, 6, 2⟩, ⟨.add, 7, 5, 0⟩, ⟨.mul, 0, 1, 2⟩,
    ⟨.sub, 6, 3, 0⟩, ⟨.mul, 0, 1, 8⟩, ⟨.add, 1, 0, 0⟩,
    ⟨.add, 8, 1, 1⟩ ]

theorem separate_outputs :
    schedule.all (fun op => op.dst != op.left && op.dst != op.right) = true := by decide +kernel

def inputs : List Slot := [0, 1, 2, 9]

def readsInitialized : List Slot → List Operation → Bool
  | slots, [] => [6, 7, 8].all (· ∈ slots)
  | slots, op :: remaining =>
    (op.left ∈ slots) && (op.right ∈ slots) && (op.dst != 9) &&
      readsInitialized (op.dst :: slots) remaining

theorem all_reads_initialized : readsInitialized inputs schedule = true := by
  decide +kernel

end Crypto.P256.PointDouble
