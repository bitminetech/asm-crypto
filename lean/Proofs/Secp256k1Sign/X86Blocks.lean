import Proofs.Secp256k1Sign.X86CallCode

namespace Crypto.Secp256k1.Sign.X86_64
open X86

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offset, first instruction index and number of instructions between calls,
    loop controls and the already linked entry, copy and exit paths. -/
def blocks : List (Nat × Nat × Nat) := [
  (0x75,34,4), (0x95,38,20), (0xdb,58,79), (0x2dd,137,6),
  (0x310,144,9), (0x33b,153,6), (0x36e,160,9), (0x3ab,174,7),
  (0x3de,182,9), (0x409,191,6), (0x43c,198,9), (0x470,209,6),
  (0x4a3,216,9), (0x4ce,225,31), (0x537,256,4), (0x557,260,3),
  (0x574,264,2), (0x589,267,22), (0x5e6,289,4), (0x606,293,4),
  (0x626,298,4), (0x646,303,4), (0x666,308,4), (0x686,313,4),
  (0x6a6,318,4), (0x6c6,323,4), (0x6e5,328,4), (0x705,333,4),
  (0x725,338,8), (0x765,346,10)]

def blockOK (os : SignImage.X86_64.System) (b : Nat × Nat × Nat) : Bool :=
  let ops := span os b.2.1 b.2.2
  ops.length == b.2.2 && checkFragment os b.1 ops

theorem blocks_checked (os : SignImage.X86_64.System) : blocks.all (blockOK os) = true := by
  cases os <;> decide +kernel

theorem block_checked (os : SignImage.X86_64.System) {off first count : Nat} {ops : List Instr}
    (member : (off,first,count) ∈ blocks) (bytes : span os first count = ops) :
    checkFragment os off ops = true := by
  have h := List.all_eq_true.mp (blocks_checked os) _ member
  simp only [blockOK, Bool.and_eq_true, bytes] at h
  exact h.2

end Crypto.Secp256k1.Sign.X86_64
