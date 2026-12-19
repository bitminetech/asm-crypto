import Proofs.Secp256k1Verify.X86CallCode

namespace Crypto.Secp256k1.Verify.X86_64
open X86

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (631,133,4), (663,138,4), (694,143,4), (726,148,4), (758,153,4), (790,158,4), (822,163,4), (854,168,4),
  (886,173,3), (912,177,3), (937,181,3), (966,185,2)]

def blockOK (b : Nat × Nat × Nat) : Bool :=
  let ops := span b.2.1 b.2.2
  ops.length == b.2.2 && checkFragment b.1 ops

theorem blocks_checked : blocks.all (blockOK ) = true := by
  decide +kernel

theorem block_checked {off first count : Nat} {ops : List Instr}
    (member : (off,first,count) ∈ blocks) (bytes : span first count = ops) :
    checkFragment off ops = true := by
  have h := List.all_eq_true.mp (blocks_checked ) _ member
  simp only [blockOK, Bool.and_eq_true, bytes] at h
  exact h.2

end Crypto.Secp256k1.Verify.X86_64
