import Proofs.SHA512Block.RISCV64BlockBoundaries
import Proofs.SHA512Block.RISCV64BlockCore

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)

theorem blockGate_effect (s : CPU) :
    execute blockGate s = s.advance (if s.reg 12#5 = 0#64 then 0x58c else 4) := by
  by_cases empty : s.reg 12#5 = 0#64 <;>
    simp [blockGate, oneBlockHeader, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
      show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, CPU.advance, empty]

private theorem blockSetup_shape (s : CPU) :
    execute blockSetup s = ((s.advance 4).put 25#5 (s.reg 2#5)).put 28#5 16#64 := by
  simp (config := {decide := true}) [blockSetup, oneBlockHeader, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem blockSetup_effect (s : CPU) :
    let out := execute blockSetup s
    out.reg 25#5 = s.reg 2#5 ∧ out.reg 28#5 = 16#64 ∧ out.pc = s.pc + 4#64 ∧
      out.mem = s.mem ∧ ∀ r, r ≠ 25#5 → r ≠ 28#5 → out.reg r = s.reg r := by
  rw [blockSetup_shape]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true})
  · simp (config := {decide := true})
  · intro r stack counter
    rw [Crypto.RISCV64.reg_put, if_neg counter, Crypto.RISCV64.reg_put,
      if_neg stack, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

/-- The real latch returns to the next block's setup or reaches the common
compressor epilogue. Its branch compares only the public remaining count. -/
theorem blockLatch_effect (s : CPU) (block : Block) (ready : CoreInput s block) (remaining : Nat)
    (fit : remaining < 2 ^ 64) (counter : s.reg 12#5 = BitVec.ofNat 64 (remaining + 1)) :
    let processed := blockCore s
    let next := execute oneBlockTail processed
    next.pc = s.pc + (if remaining = 0 then 0x584#64 else -4#64) ∧
      next.mem = processed.mem ∧ next.reg 12#5 = BitVec.ofNat 64 remaining ∧
      next.reg 2#5 = s.reg 2#5 ∧ next.reg 10#5 = s.reg 10#5 := by
  have core := blockCore_control s block ready
  have branch := countdown_view (blockCore s) 12#5 (-0x584#64) (by decide) remaining fit
    (core.2.2.2.trans counter)
  refine ⟨?_, branch.1, branch.2.2.1,
    (branch.2.1 _ (by decide)).trans core.2.1,
    (branch.2.1 _ (by decide)).trans core.2.2.1⟩
  rw [show oneBlockTail = countdownCode 12#5 (-0x584#64) by rfl, branch.2.2.2, core.1]
  split <;> rw [BitVec.add_assoc] <;> rfl

end Crypto.SHA512OneShot.RISCV64
