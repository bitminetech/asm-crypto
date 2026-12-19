import Proofs.Secp256k1Verify.ARMCallCode

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open VerifyImage.ARM64 (instructions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (440,110,4), (460,115,4), (480,120,4), (500,125,4), (520,130,4), (540,135,4), (560,140,4), (580,145,4),
  (600,150,3), (616,154,3), (632,158,3), (648,162,2)]

def blockOK (b : Nat × Nat × Nat) : Bool :=
  let ops := span b.2.1 b.2.2
  ops.length == b.2.2 && checkStraightLine (routineImage (instructions )) b.1 ops

theorem blocks_checked : blocks.all (blockOK ) = true := by
  decide +kernel

theorem block_checked {off first count : Nat} {ops : List Instr}
    (member : (off,first,count) ∈ blocks) (bytes : span first count = ops) :
    checkStraightLine (routineImage (instructions )) off ops = true := by
  have h := List.all_eq_true.mp (blocks_checked ) _ member
  simp only [blockOK, Bool.and_eq_true, bytes] at h
  exact h.2

end Crypto.Secp256k1.Verify.ARM64
