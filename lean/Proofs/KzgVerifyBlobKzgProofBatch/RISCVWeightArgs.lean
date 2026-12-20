import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def arg2 (products : Bool) (s : CPU) :=
  if products then s.mem.read64 (s.reg 2+8) + (s.reg 24 <<< 5)
  else (s.reg 17 <<< 5) + s.reg 24
def arg0 (products : Bool) (s : CPU) :=
  if products then s.reg 27 + (s.reg 24 <<< 5) else arg2 false s + (-32#64)
def arg1 (products : Bool) (s : CPU) :=
  if products then s.mem.read64 (s.reg 2) + (s.reg 24 <<< 5) else s.reg 21 + 524288#64

theorem effect (products : Bool) (s : CPU) :
    let t := execute (ops products) s
    t.reg 10 = arg0 products s ∧ t.reg 11 = arg1 products s ∧
    t.reg 12 = arg2 products s ∧ t.pc = s.pc + BitVec.ofNat 64 (size products) ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases products <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,arg2,size,
    add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (products : Bool) (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 2 = t.reg 2) :
    observations (ops products) s = observations (ops products) t := by
  simp [CPU.reg] at work
  cases products <;> simp (config := {decide := true}) [observations,ops,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
