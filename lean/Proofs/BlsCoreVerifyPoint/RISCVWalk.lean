import Proofs.BlsCoreVerifyPoint.RISCVNegNative
import Proofs.BlsG1Neg.RISCV64ActualSail
import Proofs.BlsHashToG2Point.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.BlsCoreVerifyPoint.Image
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage)
open Crypto.BlsG1Neg.RISCV64Actual (image fpCode calleeBase wrapper_valid callee_valid
  wrapper_certificate callee_certificate)

theorem wrapper_sail : CheckedSailImage riscvInstructions :=
  ⟨by decide +kernel,fun m profile i hi => decoded_official m profile i hi⟩

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem neg_wrapper : PolyImage image := by
  have all : image.all packedChunk = true := by decide +kernel
  exact ⟨⟨wrapper_valid,wrapper_certificate⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩

theorem neg_field : PolyImage fpCode := by
  have all : fpCode.all packedChunk = true := by decide +kernel
  exact ⟨⟨callee_valid,callee_certificate⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩

theorem NegRun.walk (run : NegRun base s e t) : Walk s e t := by
  obtain ⟨r,rfl,_,_,_,path,rfl,rfl⟩ := run
  have w : TextImage image base r.cpu := ⟨r.wrapperLoaded,r.wrapperExecutable⟩
  have c : TextImage fpCode (calleeBase base) r.cpu := ⟨r.calleeLoaded,r.fpExecutable⟩
  have start := Walk.poly w neg_wrapper path.path.setup
  have first := start.append (.poly (c.advance start.stable) neg_field path.path.field)
  exact first.append (.poly (w.advance first.stable) neg_wrapper path.path.finish)

#print axioms wrapper_sail
#print axioms wrapper_walk
#print axioms neg_wrapper
#print axioms neg_field
#print axioms NegRun.walk

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
