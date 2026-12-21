import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStrides

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Crypto.RISCV64 (CPU Width Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ins lift)

def pointMemory (s : CPU) :=
  let m1 := s.mem.write64 (s.reg 2 + 0#64) (s.reg 5)
  let m2 := m1.write64 (s.reg 2 + 8#64) (s.reg 5 + s.reg 6)
  let m3 := m2.write64 (s.reg 2 + 16#64) (s.reg 5 + s.reg 6 + s.reg 6)
  let m4 := m3.write64 (s.reg 2 + 24#64) (s.reg 5 + s.reg 6 + s.reg 6 + s.reg 28)
  let m5 := m4.write64 (s.reg 2 + 32#64) (s.reg 5 + s.reg 6 + s.reg 6 + s.reg 28 + s.reg 28)
  m5

theorem points_effect (s : CPU) :
    let t := execute points s
    Keep s t ∧ t.mem = pointMemory s ∧ t.pc = s.pc + 18#64 ∧
    t.reg 7 = s.reg 7 ∧
    t.reg 5 = s.reg 5 + s.reg 6 + s.reg 6 + s.reg 28 + s.reg 28 := by
  simp (config := {decide := true}) [Keep,points,store,advance,pointMemory,execute,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms points_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
