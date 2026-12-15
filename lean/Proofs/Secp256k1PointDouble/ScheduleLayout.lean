import Proofs.P256PointLoad.ARMCallCode

namespace Crypto.Secp256k1.PointDouble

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
  [ ⟨.mul, 3, 1, 1⟩, ⟨.add, 5, 3, 3⟩, ⟨.add, 6, 5, 5⟩,
    ⟨.add, 5, 6, 6⟩, ⟨.mul, 6, 1, 2⟩, ⟨.mul, 8, 2, 2⟩,
    ⟨.mul, 2, 9, 8⟩, ⟨.mul, 4, 2, 5⟩, ⟨.add, 7, 3, 2⟩,
    ⟨.mul, 8, 6, 5⟩, ⟨.add, 6, 2, 2⟩, ⟨.add, 5, 6, 2⟩,
    ⟨.sub, 6, 3, 5⟩, ⟨.mul, 5, 6, 7⟩, ⟨.add, 7, 4, 5⟩,
    ⟨.mul, 3, 0, 1⟩, ⟨.mul, 4, 6, 3⟩, ⟨.add, 6, 4, 4⟩ ]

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

end Crypto.Secp256k1.PointDouble
