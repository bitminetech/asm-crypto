import Proofs.BlsG1Mul.RISCVStandardChildTranscript
import Proofs.BlsG1Double.RISCVStandardTrace
import Proofs.BlsG1Add.RISCVStandardSerialTrace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_register)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_child_public {base : BitVec 64} (a b : Crypto.BlsG1Double.Standard.RISCV64.Invocation base)
    (s t u v : CPU) (sa sb : BorrowScope)
    (aView : a.cpu = view sa s) (bView : b.cpu = view sb t)
    (same : Crypto.BlsG1Double.Standard.RISCV64.SamePublic s t)
    (es fs : List (List Access))
    (left : Crypto.BlsG1Double.Standard.RISCV64.Transcript a (view sa u) es)
    (right : Crypto.BlsG1Double.Standard.RISCV64.Transcript b (view sb v) fs) : es = fs := by
  have h : Crypto.BlsG1Double.Standard.RISCV64.SamePublic a.cpu b.cpu := by
    rw [aView, bView]
    exact ⟨by simpa only [view_pc] using same.pc,
      by simpa only [view_register] using same.sp,
      by simpa only [view_register] using same.input,
      by simpa only [view_register] using same.result,
      by simpa only [view_register] using same.link⟩
  exact Crypto.BlsG1Double.Standard.RISCV64.transcript_public a b h left right

theorem add_child_public {base : BitVec 64} (a b : Crypto.BlsG1Add.Standard.RISCV64.Invocation base)
    (s t u v : CPU) (sa sb : BorrowScope)
    (aView : a.cpu = view sa s) (bView : b.cpu = view sb t)
    (same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic s t)
    (es fs : List (List Access))
    (left : Crypto.BlsG1Add.Standard.RISCV64.Transcript a (view sa u) es)
    (right : Crypto.BlsG1Add.Standard.RISCV64.Transcript b (view sb v) fs) : es = fs := by
  have h : Crypto.BlsG1Add.Standard.RISCV64.SamePublic a.cpu b.cpu := by
    rw [aView, bView]
    exact ⟨by simpa only [view_pc] using same.pc,
      by simpa only [view_register] using same.sp,
      by simpa only [view_register] using same.first,
      by simpa only [view_register] using same.second,
      by simpa only [view_register] using same.result,
      by simpa only [view_register] using same.link⟩
  exact Crypto.BlsG1Add.Standard.RISCV64.serial_public a b h left right

#print axioms double_child_public
#print axioms add_child_public
end Crypto.BlsG1Mul.Standard.RISCV64
