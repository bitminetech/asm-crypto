import Proofs.BlsG2Uncompress.ARMInfinityScan
import Proofs.BlsG2Uncompress.ARMFlags
import Proofs.BlsG2Uncompress.ARMReturn
import Proofs.BlsG2Uncompress.ARMInputCopy

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)
open Crypto.ARM64.Linked (Operation PureOperation)

abbrev Checked (offset : Nat) (ops : List Instr) : Prop :=
  checkStraightLine (routineImage arm64Instructions) offset ops = true

theorem entry_checked : Checked 0x0 saveArguments := by decide +kernel

theorem header_checked : Checked 0x28 readHeader := by decide +kernel

theorem compression_bit_checked :
    let op := Arm64.Instr.tbz .W32 false .x21 7 0x2c4
    testCompressed = [op] ∧ decodeAt (routineImage arm64Instructions) 0x2c = some op ∧ Operation op := by
  exact ⟨by decide +kernel, by decide +kernel, Operation.pure (PureOperation.testBit .W32 false .x21 7 0x2c4)⟩

theorem infinity_bit_checked :
    let op := Arm64.Instr.tbz .W32 false .x21 6 0x104
    testInfinity = [op] ∧ decodeAt (routineImage arm64Instructions) 0x30 = some op ∧ Operation op := by
  exact ⟨by decide +kernel, by decide +kernel, Operation.pure (PureOperation.testBit .W32 false .x21 6 0x104)⟩

theorem infinity_header_checked : Checked 0x34 compareInfinityHeader := by decide +kernel

theorem tail_scan_checked : Checked 0x3c scanInfinityTail := by decide +kernel

theorem tail_branch_checked : Checked 0xac testInfinityTail := by decide +kernel

theorem input_copy_checked : Checked 0x134 copyInput := by decide +kernel

theorem mask_checked : Checked 0x16c maskInput := by decide +kernel

theorem high_status_checked : Checked 0x184 testHigh := by decide +kernel

theorem low_status_checked : Checked 0x194 testLow := by decide +kernel

theorem sqrt_status_checked : Checked 0x1d4 testSqrt := by decide +kernel

theorem compare_sign_checked : Checked 0x2b0 compareSign := by decide +kernel

theorem success_checked : Checked 0x2cc returnSuccess := by decide +kernel

theorem failure_checked : Checked 0x2f0 returnFailure := by decide +kernel

#print axioms entry_checked
#print axioms header_checked
#print axioms compression_bit_checked
#print axioms infinity_bit_checked
#print axioms infinity_header_checked
#print axioms tail_scan_checked
#print axioms tail_branch_checked
#print axioms input_copy_checked
#print axioms mask_checked
#print axioms high_status_checked
#print axioms low_status_checked
#print axioms sqrt_status_checked
#print axioms compare_sign_checked
#print axioms success_checked
#print axioms failure_checked

end Crypto.BlsG2Uncompress.ARM64
