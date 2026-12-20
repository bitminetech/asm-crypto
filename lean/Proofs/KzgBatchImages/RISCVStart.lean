import Proofs.KzgBatchImages.Entry
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.BlsXmd.RISCVProgram
import Proofs.AES128CTR.RISCV64Code

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Width Reg)
open Crypto.Poly1305.RISCV64 (Op execute callerEnter caller_enter_execution reservedStack
  savedBase execute_append)
open Crypto.BlsXmd.RISCV64 (mov ld ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def locals : Wrapper → Nat
  | .blob => 48
  | .cell => 176
  | .recover => 16

def copies := [mov 9 10, mov 18 11, mov 19 12, mov 20 13, mov 21 14, mov 22 15]

def captureArgs : Wrapper → List Op
  | .blob => [mov 9 10, mov 21 14, mov 22 15, ld 23 11 16]
  | .cell => copies ++ [mov 23 16, ld 24 18 16]
  | .recover => copies

def startCode (w : Wrapper) := callerEnter (locals w) ++ captureArgs w

def lifted (w : Wrapper) := (startCode w).map Crypto.AES128CTR.RISCV64.Op.core

theorem start_image :
    (KzgVerifyBlobKzgProofBatch.Image.riscvInstructions.take 18).mapM decodeChunk = some (lifted .blob) ∧
    (KzgVerifyCellKzgProofBatch.Image.riscvInstructions.take 22).mapM decodeChunk = some (lifted .cell) ∧
    (KzgRecoverCellsAndKzgProofs.Image.riscvInstructions.take 20).mapM decodeChunk = some (lifted .recover) := by
  decide +kernel

def stackMemory (s : CPU) := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

def guardPC : Wrapper → Addr
  | .blob => 38
  | .cell => 46
  | .recover => 40

def listCount (s : CPU) := (stackMemory s).read64 (s.reg 11 + 16)

def arguments (s t : CPU) : Wrapper → Prop
  | .blob => t.reg 21 = s.reg 14 ∧ t.reg 22 = s.reg 15 ∧ t.reg 23 = listCount s
  | .cell => t.reg 18 = s.reg 11 ∧ t.reg 19 = s.reg 12 ∧ t.reg 20 = s.reg 13 ∧
      t.reg 21 = s.reg 14 ∧ t.reg 22 = s.reg 15 ∧ t.reg 23 = s.reg 16 ∧ t.reg 24 = listCount s
  | .recover => t.reg 18 = s.reg 11 ∧ t.reg 19 = s.reg 12 ∧ t.reg 20 = s.reg 13 ∧
      t.reg 21 = s.reg 14 ∧ t.reg 22 = s.reg 15

theorem start_effect (w : Wrapper) (s : CPU) :
    let t := execute (startCode w) s
    t.pc = s.pc + guardPC w ∧ t.reg 2 = reservedStack s (locals w) ∧
      t.mem = stackMemory s ∧ t.reg 9 = s.reg 10 ∧ arguments s t w := by
  dsimp only [startCode]
  rw [execute_append]
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s (locals w)
  generalize execute (callerEnter (locals w)) s = u at regs pc mem ⊢
  cases w <;> simp (config := {decide := true}) [execute, captureArgs, copies, mov, ld, ins, lift,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, BitVec.add_assoc, CPU.advance, CPU.put, CPU.reg, pc, mem, regs,
    arguments, listCount, stackMemory, guardPC]

#print axioms start_image
#print axioms start_effect
end Crypto.Kzg.BatchImages.RISCV64
