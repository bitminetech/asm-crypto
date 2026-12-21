import Proofs.KzgVerifyCellKzgProofBatch.RISCVEnter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
open CountChecks (Frame frame)
open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def advance : Op := ins (.addi 22 22 8) 2

theorem image :
    ((riscvInstructions.drop 26).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core advance] := by
  decide +kernel

def next (s : CPU) := execute [advance] (execute guardOps s)

theorem guard_frame (s : CPU) (fit : CountFits (s.reg 24)) :
    frame (execute guardOps s) = frame s := by
  rw [guard_effect s fit]
  simp (config := {decide := true}) [frame,checked,CPU.reg,CPU.put]
  funext k
  cases k <;> simp (config := {decide := true}) [Counts.Field.key,BatchImages.RISCV64.Lengths.site]

private theorem advanced (s : CPU) :
    (execute [advance] s).pc = s.pc + 2#64 ∧
    frame (execute [advance] s) = {frame s with work := (frame s).work + 8} := by
  simp (config := {decide := true}) [execute,advance,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,frame]
  funext k
  cases k <;> simp (config := {decide := true}) [Counts.Field.key,BatchImages.RISCV64.Lengths.site]

theorem next_effect (s : CPU) (fit : CountFits (s.reg 24))
    (enough : required (s.reg 24).toNat ≤ (capacity s).toNat) :
    (next s).pc = s.pc + 18#64 ∧
    frame (next s) = {frame s with work := (frame s).work + 8} := by
  have pc : (execute guardOps s).pc = s.pc + 16#64 := by
    rw [guard_effect s fit]
    simp only [checked,if_neg (Nat.not_lt_of_le enough)]
  obtain ⟨pos,fr⟩ := advanced (execute guardOps s)
  rw [guard_frame s fit] at fr
  refine ⟨?_,fr⟩
  rw [next,pos,pc,BitVec.add_assoc]
  rfl

#print axioms image
#print axioms next_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
