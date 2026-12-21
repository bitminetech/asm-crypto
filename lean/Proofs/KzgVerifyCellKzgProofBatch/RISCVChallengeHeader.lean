import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeSize

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Arrays (Keep)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift mov add)

def memory (s : CPU) :=
  let m1 := s.mem.write64 (s.reg 22 + 274472#64) (s.mem.read64 (s.reg 2 + 88#64))
  let m2 := m1.write64 (s.reg 22 + 274480#64) (m1.read64 (s.reg 2))
  let m3 := m2.write64 (s.reg 22 + 274488#64) (s.reg 24)
  let m4 := m3.write64 (s.reg 22 + 274496#64) (m3.read64 (s.reg 2 + 8#64))
  let m5 := m4.write64 (s.reg 22 + 274504#64) (s.reg 19)
  let m6 := m5.write64 (s.reg 22 + 274512#64) (s.reg 20)
  let m7 := m6.write64 (s.reg 22 + 274520#64) (s.reg 21)
  m7

theorem header_effect (s : CPU) :
    let t := execute header s
    Keep s t ∧ t.mem = memory s ∧ t.pc = s.pc + 46#64 ∧
    t.reg 26 = s.reg 22 + 274472#64 := by
  simp (config := {decide := true}) [Keep,header,memory,add,Width.store,CPU.write,
    execute,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms header_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
