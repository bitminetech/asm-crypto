import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.BlsXmd.RISCV64 (mov ins li lift add)
open Crypto.Poly1305.RISCV64 (Op execute)

def input (s : CPU) : Rows → BitVec 64
  | .commitments => s.reg 25 * 48#64 + s.reg 18
  | .cells => s.reg 20 + (s.reg 25 <<< 11)
  | .proofs => s.reg 25 * 48#64 + s.reg 21

def output (s : CPU) : Rows → BitVec 64
  | .commitments => s.mem.read64 (s.reg 2 + 88#64) * 144#64 + s.mem.read64 (s.reg 2 + 16#64)
  | .cells => s.mem.read64 (s.reg 2 + 32#64) + (s.reg 25 <<< 11)
  | .proofs => s.reg 25 * 144#64 + s.mem.read64 (s.reg 2 + 24#64)

def argumentSize : Rows → BitVec 64
  | .commitments => 26
  | .cells => 20
  | .proofs => 22

theorem arguments (r : Rows) (s : CPU) :
    let t := execute (args r) s
    t.reg 10 = input s r ∧
    t.reg 11 = (if r = .cells then s.pc + 1042#64 else output s r) ∧
    (r = .cells → t.reg 12 = output s r) ∧
    t.pc = s.pc + argumentSize r ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.reg 25 = s.reg 25 ∧
    (r = .commitments → t.reg 26 = input s r) := by
  cases r <;> simp (config := {decide := true}) [execute,args,input,output,argumentSize,add,mov,li,
    ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  all_goals simp [BitVec.ofNat_mul]

#print axioms arguments
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
