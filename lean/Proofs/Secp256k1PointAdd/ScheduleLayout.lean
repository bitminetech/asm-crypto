import Proofs.P256PointLoad.ARMCallCode

namespace Crypto.Secp256k1.PointAdd

open Crypto.P256.PointLoad.ARM64 (FieldOp)

abbrev Slot := Fin 15

structure Operation where
  kind : FieldOp
  dst : Slot
  left : Slot
  right : Slot
  deriving DecidableEq

/-- Slots 0–13 are the aligned local fields. Slot 14 denotes the
    read-only linked secp256k1 coefficient. -/
def schedule : List Operation :=
  [ ⟨.mul, 6, 0, 3⟩, ⟨.mul, 7, 1, 4⟩, ⟨.mul, 8, 2, 5⟩,
    ⟨.add, 9, 0, 1⟩, ⟨.add, 10, 3, 4⟩, ⟨.mul, 12, 9, 10⟩,
    ⟨.add, 10, 6, 7⟩, ⟨.sub, 13, 12, 10⟩, ⟨.add, 10, 1, 2⟩,
    ⟨.add, 11, 4, 5⟩, ⟨.mul, 9, 10, 11⟩, ⟨.add, 11, 7, 8⟩,
    ⟨.sub, 4, 9, 11⟩, ⟨.add, 11, 0, 2⟩, ⟨.add, 12, 3, 5⟩,
    ⟨.mul, 0, 11, 12⟩, ⟨.add, 12, 6, 8⟩, ⟨.sub, 10, 0, 12⟩,
    ⟨.add, 11, 6, 6⟩, ⟨.add, 5, 11, 6⟩, ⟨.mul, 0, 14, 8⟩,
    ⟨.add, 11, 7, 0⟩, ⟨.sub, 12, 7, 0⟩, ⟨.mul, 1, 14, 10⟩,
    ⟨.mul, 9, 4, 1⟩, ⟨.mul, 8, 13, 12⟩, ⟨.sub, 6, 8, 9⟩,
    ⟨.mul, 10, 1, 5⟩, ⟨.mul, 9, 12, 11⟩, ⟨.add, 7, 9, 10⟩,
    ⟨.mul, 9, 5, 13⟩, ⟨.mul, 0, 11, 4⟩, ⟨.add, 8, 0, 9⟩ ]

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

end Crypto.Secp256k1.PointAdd
