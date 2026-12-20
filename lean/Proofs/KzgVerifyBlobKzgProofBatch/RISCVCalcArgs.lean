import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


def arg0 (eval : Bool) (s : CPU) :=
  if eval then (s.reg 24 <<< 5) + s.reg 27 else (s.reg 24 <<< 17) + s.reg 18

def arg1 (eval : Bool) (s : CPU) :=
  if eval then s.reg 21 else s.reg 24 * 48#64 + s.reg 19

def arg2 (s : CPU) := s.reg 21 + 131072#64
def arg3 (eval : Bool) (s : CPU) := (s.reg 24 <<< 5) + s.reg (if eval then 8 else 27)
def size (eval : Bool) : Addr := if eval then 28 else 42

theorem effect (eval : Bool) (s : CPU) :
    let t := execute (ops eval) s
    t.reg 10 = arg0 eval s ∧ t.reg 11 = arg1 eval s ∧
    t.reg 12 = arg2 s ∧ t.reg 13 = arg3 eval s ∧
    t.pc = s.pc + size eval ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem.write64 (arg2 s) (capacity eval) := by
  cases eval <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,arg2,arg3,size,capacity,
    add,li,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step]
  all_goals simp [CPU.reg,Crypto.RISCV64.Width.store,BitVec.add_assoc]
  all_goals simp [BitVec.ofNat_mul]

#print axioms effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
