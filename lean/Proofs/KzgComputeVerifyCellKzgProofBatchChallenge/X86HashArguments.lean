import Proofs.X86_64.Memory64
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashCall

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.Baseline (Address)

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)

/-- The loop counter is the number of cells on the exit edge. The new
register-only multiplications consume this counter and the saved m. -/
theorem hash_arguments (s : Cpu) (b : Buffers) (q : Request)
    (live : s.ms = none) (req : s.regs.get .r15 = b.request.base)
    (count : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m)
    (index : s.regs.get .rax = BitVec.ofNat 64 q.n) :
    let u := execute hashArgs s
    u.rip = s.rip + 38#64 ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none ∧
    b.HashCall q (byteView s.mem) (byteView u.mem) (u.regs.get .rdi) (u.regs.get .rsi) (u.regs.get .rdx) := by
  have work : hashWork s = (b.work q.m q.n).base := by
    rw [hashWork,req,count,b.scaled_work]
  have size : hashSize s = CellChallenge.scratchWord (BitVec.ofNat 64 q.m) (BitVec.ofNat 64 q.n) := by
    rw [hashSize,count,index]
  have h := hashArgs_effect s live
  refine ⟨h.pc,h.saved _ (by decide) (by decide) (by decide) (by decide) (by decide),h.live,
    h.requestPtr.trans req,h.workPtr.trans work,?_,?_⟩
  · rw [h.resultPtr,req,b.field_base]
  · rw [h.memory,byteView_write64,work,size]
    rfl

#print axioms hash_arguments
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
