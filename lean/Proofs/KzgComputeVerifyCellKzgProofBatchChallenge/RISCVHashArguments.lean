import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashCall

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address)

open Crypto.RISCV64 (CPU reg_advance reg_put)
open Crypto.Kzg.FrInverse.RISCV64 (run)

theorem hash_arguments (s : CPU) (b : Buffers) (q : Request)
    (header : b.Prepared q s.mem) (req : s.reg 22 = b.request.base)
    (count : s.reg 24 = BitVec.ofNat 64 q.m) :
    let u := run hashArgs s
    u.pc = s.pc + 58#64 ∧ u.reg 2 = s.reg 2 ∧
    b.HashCall q s.mem u.mem (u.reg 10) (u.reg 11) (u.reg 12) := by
  have work : hashWork s = (b.work q.m q.n).base := by
    rw [hashWork,req,count,b.shifted_work]
  have size : hashSize s = CellChallenge.scratchWord (BitVec.ofNat 64 q.m) (BitVec.ofNat 64 q.n) := by
    rw [hashSize,req,header.counts.1,header.counts.2]
  simp only [hashArgs_effect,hashReady,Crypto.RISCV64.pc_write,Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_write,Crypto.RISCV64.reg_write,reg_advance]
  simp (config := {decide := true}) only [reg_put,if_true,if_false]
  exact ⟨True.intro,True.intro,req,work,by rw [req,b.field_base],by rw [work,size];rfl⟩

#print axioms hash_arguments
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
