import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def arg0 (first : Bool) (s : CPU) :=
  if first then (s.reg 24 <<< 5) + s.reg 8 else s.reg 18 + 464#64
def arg1 (first : Bool) (s : CPU) :=
  if first then s.reg 18 + 464#64 else s.reg 18

theorem effect (first : Bool) (s : CPU) :
    let t := execute (ops first) s
    t.reg 10 = arg0 first s ∧ t.reg 11 = arg1 first s ∧

    t.pc = s.pc + BitVec.ofNat 64 (size first) ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases first <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,size,
    mov,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (first : Bool) (s t : CPU) (pc : s.pc = t.pc) (_work : s.reg 2 = t.reg 2) :
    observations (ops first) s = observations (ops first) t := by
  cases first <;> simp (config := {decide := true}) [observations,ops,mov,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
