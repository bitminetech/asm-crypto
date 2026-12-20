import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (eval : Bool) (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 21 = t.reg 21) :
    observations (ops eval) s = observations (ops eval) t := by
  simp [CPU.reg] at work
  cases eval <;> simp (config := {decide := true}) [observations,ops,add,mov,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

theorem granted (eval : Bool) (s : CPU) (write : (Access.write (arg2 s) .double).permitted s.mem = true) :
    DataGrants ((ops eval).map core) s := by
  cases eval <;> simp (config := {decide := true}) [DataGrants,ops,add,mov,li,ins,lift,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  all_goals exact write

#print axioms same_trace
#print axioms granted

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
