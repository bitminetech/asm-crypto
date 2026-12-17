import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashCall

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Baseline (Address)

open Arm64 Crypto.ARM64.Imported

theorem hash_arguments (s : State) (b : Buffers) (q : Request)
    (header : b.Prepared q s.mem) (req : s.readReg64 .x24 = b.request.base)
    (count : s.readReg64 .x26 = BitVec.ofNat 64 q.m)
    (first : s.mem.canRead b.request.base 8 = true)
    (third : s.mem.canRead (b.request.base + 16#64) 8 = true)
    (grant : s.mem.canWrite (b.work q.m q.n).base 8 = true) :
    let u := runDecoded hashArgs s
    u.pc = s.pc + 48#64 ∧ u.sp = s.sp ∧ u.status = s.status ∧
    b.HashCall q s.mem u.mem (u.readReg64 .x0) (u.readReg64 .x1) (u.readReg64 .x2) := by
  have work : hashWork s = (b.work q.m q.n).base := by
    rw [hashWork,req,count,b.shifted_work]
  have size : hashSize s = CellChallenge.scratchWord (BitVec.ofNat 64 q.m) (BitVec.ofNat 64 q.n) := by
    rw [hashSize,req,header.counts.1,header.counts.2]
  rw [hashArgs_effect _ (req.symm ▸ first) (by rw [req];exact third) (by rw [work];exact grant)]
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
  · change s.readReg64 .x24 = _
    exact req
  · change hashWork s = _
    exact work
  · change s.readReg64 .x24 + 64#64 = _
    rw [req,b.field_base]
  · change s.mem.write64 (hashWork s) (hashSize s) = _
    rw [work,size]
    rfl

#print axioms hash_arguments
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
