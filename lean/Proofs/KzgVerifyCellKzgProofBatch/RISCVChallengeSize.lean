import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Arrays (Keep)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift mov add)

def extent (s : CPU) :=
  CellChallenge.scratchWord (s.mem.read64 (s.reg 10))
    (s.mem.read64 (s.reg 10 + 16#64))

theorem size_effect (s : CPU) :
    let t := execute size s
    Keep s t ∧ t.mem = s.mem.write64 (s.reg 11) (extent s) ∧
    t.pc = s.pc + 36#64 ∧
    t.reg 10 = s.reg 10 ∧ t.reg 11 = s.reg 11 ∧ t.reg 12 = s.reg 12 := by
  simp (config := {decide := true}) [size,Keep,extent,CellChallenge.scratchWord,
    li,add,Width.store,CPU.write,execute,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  simp [BitVec.ofNat_mul]

#print axioms size_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
