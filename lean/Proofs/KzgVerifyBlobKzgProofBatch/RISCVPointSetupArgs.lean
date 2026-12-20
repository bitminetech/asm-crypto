import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def arg0 (kind : Kind) (s : CPU) := match kind with
  | .mul => s.reg 18 + 464#64
  | .delta => s.reg 25 + s.reg 24 * 144#64
  | .packet => s.reg 21 + 524640#64
def arg1 (kind : Kind) (s : CPU) := match kind with
  | .mul => s.reg 18
  | .delta => s.reg 18 + 608#64
  | .packet => s.reg 21 + 524496#64
def arg2 (kind : Kind) (s : CPU) := match kind with
  | .mul => s.reg 18 + 608#64
  | .delta => s.mem.read64 (s.reg 2+16#64) + s.reg 24 * 144#64
  | .packet => s.reg 24 + 440#64

theorem effect (kind : Kind) (s : CPU) :
    let t := execute (ops kind) s
    t.reg 10 = arg0 kind s ∧ t.reg 11 = arg1 kind s ∧
    t.reg 12 = arg2 kind s ∧ t.pc = s.pc + BitVec.ofNat 64 (size kind) ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases kind <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,arg2,size,
    li,mov,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

  all_goals simp [BitVec.ofNat_mul]

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (kind : Kind) (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 2 = t.reg 2) :
    observations (ops kind) s = observations (ops kind) t := by
  simp [CPU.reg] at work
  cases kind <;> simp (config := {decide := true}) [observations,ops,li,mov,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
