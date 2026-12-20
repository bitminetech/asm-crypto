import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


def points (l : Linear) (s : CPU) := if l = .differences then s.mem.read64 (s.reg 2 + 16#64) else s.reg 26
def scalars (l : Linear) (s : CPU) := s.mem.read64 (s.reg 2 + scalar l)
def buffer (s : CPU) := s.mem.read64 (s.reg 2 + 32#64)
def dest (l : Linear) (s : CPU) := s.reg 21 + (524288#64 + gap l)

theorem fetched (l : Linear) (s : CPU) :
    let t := execute (fetch l) s
    t.reg 10 = dest l s ∧ t.reg 11 = points l s ∧
    t.reg 12 = scalars l s ∧ t.reg 13 = s.reg 23 ∧
    t.reg 14 = buffer s ∧ t.pc = s.pc+20#64 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases l <;> simp (config := {decide := true}) [execute,fetch,points,scalars,buffer,dest,
    add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

theorem prepared (s : CPU) :
    let t := execute (store ++ arrange) s
    t.reg 10 = s.reg 11 ∧ t.reg 11 = s.reg 12 ∧
    t.reg 12 = s.reg 14 ∧ t.reg 13 = s.reg 14 + 8#64 ∧
    t.reg 14 = s.reg 10 ∧ t.pc = s.pc+30#64 ∧
    t.reg 2 = s.reg 2 ∧
    t.mem = (s.mem.write64 (s.reg 14) (s.reg 13)).write64
      (s.reg 14 + 8#64) (37160#64 + (s.reg 13 <<< 5)) := by
  simp (config := {decide := true}) [execute,store,arrange,add,li,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms fetched
#print axioms prepared
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
