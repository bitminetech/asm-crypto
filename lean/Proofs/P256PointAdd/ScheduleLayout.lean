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
    ⟨.add, 9, 0, 1⟩, ⟨.add, 10, 3, 4⟩, ⟨.mul, 9, 9, 10⟩,
    ⟨.add, 10, 6, 7⟩, ⟨.sub, 9, 9, 10⟩, ⟨.add, 10, 1, 2⟩,
    ⟨.add, 11, 4, 5⟩, ⟨.mul, 10, 10, 11⟩, ⟨.add, 11, 7, 8⟩,
    ⟨.sub, 10, 10, 11⟩, ⟨.add, 11, 0, 2⟩, ⟨.add, 12, 3, 5⟩,
    ⟨.mul, 11, 11, 12⟩, ⟨.add, 12, 6, 8⟩, ⟨.sub, 12, 11, 12⟩,
    ⟨.mul, 13, 14, 8⟩, ⟨.sub, 11, 12, 13⟩, ⟨.add, 13, 11, 11⟩,
    ⟨.add, 11, 11, 13⟩, ⟨.sub, 13, 7, 11⟩, ⟨.add, 11, 7, 11⟩,
    ⟨.mul, 12, 14, 12⟩, ⟨.add, 7, 8, 8⟩, ⟨.add, 8, 7, 8⟩,
    ⟨.sub, 12, 12, 8⟩, ⟨.sub, 12, 12, 6⟩, ⟨.add, 7, 12, 12⟩,
    ⟨.add, 12, 7, 12⟩, ⟨.add, 7, 6, 6⟩, ⟨.add, 6, 7, 6⟩,
    ⟨.sub, 6, 6, 8⟩, ⟨.mul, 7, 10, 12⟩, ⟨.mul, 8, 6, 12⟩,
    ⟨.mul, 12, 11, 13⟩, ⟨.add, 12, 12, 8⟩, ⟨.mul, 11, 9, 11⟩,
    ⟨.sub, 11, 11, 7⟩, ⟨.mul, 13, 10, 13⟩, ⟨.mul, 7, 9, 6⟩,
    ⟨.add, 13, 13, 7⟩ ]

def inputs : List Slot := [0, 1, 2, 3, 4, 5, 14]

def readsInitialized : List Slot → List Operation → Bool
  | slots, [] => [11, 12, 13].all (· ∈ slots)
  | slots, op :: remaining =>
    (op.left ∈ slots) && (op.right ∈ slots) && (op.dst != 14) &&
      readsInitialized (op.dst :: slots) remaining

theorem all_reads_initialized : readsInitialized inputs schedule = true := by
  decide +kernel

end Crypto.P256.PointAdd
