import Proofs.Secp256k1Verify.RISCVCallCode

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (1478,422,4), (1490,427,5), (1508,433,4), (1520,438,4), (1532,443,4), (1544,448,4), (1556,453,4), (1568,458,4),
  (1580,463,3), (1590,467,3), (1600,471,3), (1610,475,2)]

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

end Crypto.Secp256k1.Verify.RISCV64
