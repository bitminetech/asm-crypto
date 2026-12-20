import Proofs.P256Verify.ARMCallCode

namespace Crypto.P256.Verify.ARM64
open Arm64
open VerifyImage.ARM64 (instructions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (436,109,4), (456,114,4), (476,119,4), (496,124,4), (516,129,4), (536,134,4), (556,139,4), (576,144,4),
  (596,149,3), (612,153,3), (628,157,3), (644,161,2)]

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

end Crypto.P256.Verify.ARM64
