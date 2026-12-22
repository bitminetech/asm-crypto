import Proofs.Secp256k1Sign.ARMCallCode

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offset, first instruction index and number of instructions between calls,
    loop controls and the already linked entry, copy and exit paths. -/
def blocks : List (Nat × Nat × Nat) := [
  (0x7c,31,3), (0x88,34,16), (0xc8,50,63), (0x1c4,113,8),
  (0x1e8,122,6), (0x200,128,8), (0x224,137,6), (0x24c,147,8),
  (0x270,156,6), (0x288,162,8), (0x2ac,171,6), (0x2cc,179,8),
  (0x2f0,188,6), (0x308,194,16), (0x34c,211,5), (0x360,216,3),
  (0x36c,219,4), (0x380,224,2), (0x38c,227,18), (0x3d4,245,2),
  (0x3dc,247,4), (0x3f0,252,4), (0x404,257,4), (0x418,262,4),
  (0x42c,267,4), (0x440,272,4), (0x454,277,4), (0x468,282,4),
  (0x47c,287,4), (0x490,292,6), (0x4a8,298,7)]

def blockOK (os : SignImage.ARM64.System) (b : Nat × Nat × Nat) : Bool :=
  let ops := span os b.2.1 b.2.2
  ops.length == b.2.2 && checkStraightLine (routineImage (instructions os)) b.1 ops

theorem blocks_checked (os : SignImage.ARM64.System) : blocks.all (blockOK os) = true := by
  cases os <;> decide +kernel

theorem block_checked (os : SignImage.ARM64.System) {off first count : Nat} {ops : List Instr}
    (member : (off,first,count) ∈ blocks) (bytes : span os first count = ops) :
    checkStraightLine (routineImage (instructions os)) off ops = true := by
  have h := List.all_eq_true.mp (blocks_checked os) _ member
  simp only [blockOK, Bool.and_eq_true, bytes] at h
  exact h.2

theorem mark_checked (os) : decodeAt (routineImage (instructions os)) 0x348 = some mark := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.ARM64
