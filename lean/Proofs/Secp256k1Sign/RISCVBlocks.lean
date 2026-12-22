import Proofs.Secp256k1Sign.RISCVCallCode

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offset, first instruction index and number of instructions between calls,
    loop controls and the already linked entry, copy and exit paths. -/
def blocks : List (Nat × Nat × Nat) := [
  (0x1cc,131,4), (0x1d4,135,122), (0x382,257,69), (0x48c,326,7),
  (0x4a6,333,65), (0x596,402,8), (0x5ae,411,8), (0x5be,419,8),
  (0x5d6,428,8), (0x602,444,8), (0x612,452,8), (0x62a,461,8),
  (0x63a,469,117), (0x7d6,586,4), (0x7e0,590,3), (0x7ea,594,2),
  (0x7f2,597,42), (0x898,639,4), (0x8a8,643,4), (0x8b4,648,4),
  (0x8c0,653,4), (0x8cc,658,4), (0x8d8,663,4), (0x8e4,668,4),
  (0x8f0,673,5), (0x902,679,4), (0x90e,684,4), (0x91a,689,8),
  (0x93a,697,11)]

def blockOK (base : Addr) (b : Nat × Nat × Nat) : Bool :=
  let ops := span b.2.1 b.2.2
  ops.length == b.2.2 && checkFragment (program base) () b.1 ops

theorem blocks_checked (base : Addr) : blocks.all (blockOK base) = true := by
  change blocks.all (blockOK 0) = true
  decide +kernel

theorem block_checked (base : Addr) {off first count : Nat} {ops : List Op}
    (member : (off,first,count) ∈ blocks) (bytes : span first count = ops) :
    checkFragment (program base) () off ops = true := by
  have h := List.all_eq_true.mp (blocks_checked base) _ member
  simp only [blockOK, Bool.and_eq_true, bytes] at h
  exact h.2

end Crypto.Secp256k1.Sign.RISCV64
