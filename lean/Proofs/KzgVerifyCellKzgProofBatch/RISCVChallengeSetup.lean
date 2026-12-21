import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeOps
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptPrepared

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Arrays (Keep)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift mov add)

theorem setup_effect (s : CPU) :
    let t := execute setup s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 12#64 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.mem.read64 (s.reg 2 + 72#64) ∧
    t.reg 12 = s.reg 22 + 262144#64 := by
  simp (config := {decide := true}) [setup,Keep,mov,
    execute,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms setup_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
