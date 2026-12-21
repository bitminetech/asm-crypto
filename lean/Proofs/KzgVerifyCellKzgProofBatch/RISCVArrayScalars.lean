import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayPoints

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Crypto.RISCV64 (CPU Width Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ins lift)

def scalarMemory (s : CPU) :=
  let m1 := s.mem.write64 (s.reg 2 + 40#64) (s.reg 5 + (s.reg 24 <<< 11))
  let m2 := m1.write64 (s.reg 2 + 48#64) (s.reg 5 + (s.reg 24 <<< 11) + s.reg 7)
  let m3 := m2.write64 (s.reg 2 + 56#64) (s.reg 5 + (s.reg 24 <<< 11) + s.reg 7 + s.reg 7)
  let m4 := m3.write64 (s.reg 2 + 64#64) (s.reg 5 + (s.reg 24 <<< 11) + s.reg 7 + s.reg 7 + s.reg 7)
  let m5 := m4.write64 (s.reg 2 + 72#64) (s.reg 5 + (s.reg 24 <<< 11) + s.reg 7 + s.reg 7 + s.reg 7 + s.reg 7)
  m5

theorem scalars_effect (s : CPU) :
    let t := execute scalars s
    Keep s t ∧ t.mem = scalarMemory s ∧ t.pc = s.pc + 24#64 ∧
    t.reg 5 = s.reg 5 + (s.reg 24 <<< 11) + s.reg 7 + s.reg 7 + s.reg 7 + s.reg 7 := by
  simp (config := {decide := true}) [Keep,scalars,store,advance,scalarMemory,execute,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms scalars_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
