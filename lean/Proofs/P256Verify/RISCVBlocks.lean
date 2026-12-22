import Proofs.P256Verify.RISCVCallCode

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (1470,420,4), (1482,425,5), (1500,431,4), (1512,436,4), (1524,441,4), (1536,446,4), (1548,451,4), (1560,456,4),
  (1572,461,3), (1582,465,3), (1592,469,3), (1602,473,2)]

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

end Crypto.P256.Verify.RISCV64
