import Proofs.P256Verify.X86CallCode

namespace Crypto.P256.Verify.X86_64
open X86

set_option maxRecDepth 95000
set_option maxHeartbeats 180000000

/-- Byte offsets, instruction indices and lengths of the argument blocks. -/
def blocks : List (Nat × Nat × Nat) := [
  (624,132,4), (656,137,4), (687,142,4), (719,147,4), (751,152,4), (783,157,4), (815,162,4), (847,167,4),
  (879,172,3), (905,176,3), (930,180,3), (959,184,2)]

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

end Crypto.P256.Verify.X86_64
