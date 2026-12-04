import Proofs.BlsG1Neg.RISCV64Code
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def copyBody : List Op := copyWord.take 5
def copyBranch : List Op := copyWord.drop 5

theorem copy_split : copyWord = copyBody ++ copyBranch := rfl

@[local simp] private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 :=
  Crypto.RISCV64.reg_zero s

@[local simp] private theorem register_projection (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (r : BitVec 5) : (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (w r : BitVec 5) (value : Addr) : (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

set_option maxRecDepth 8192 in
theorem copy_body_effect (s : CPU) :
    let out := execute copyBody s
    out.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) ∧
    out.reg 29#5 = s.reg 29#5 + 8#64 ∧ out.reg 30#5 = s.reg 30#5 + 8#64 ∧
    out.reg 7#5 = s.reg 7#5 - 1#64 ∧ out.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [copyBody, copyWord, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem copy_branch_effect (s : CPU) :
    execute copyBranch s =
      (if s.reg 7#5 = 0#64 then s.advance 4 else ⟨s.pc + (-14#64), s.regs, s.mem⟩) := by
  change (if (s.reg 7#5 != s.reg 0#5) then ⟨s.pc + (-14#64), s.regs, s.mem⟩ else s.advance 4) = _
  rw [zero_register]
  by_cases zero : s.reg 7#5 = 0#64 <;> simp [zero]

private theorem decrement_zero (x : Addr) (h : x - 1#64 = 0#64) : x = 1#64 := by
  have cancel := BitVec.sub_add_cancel x 1#64
  rw [h, BitVec.zero_add] at cancel
  exact cancel.symm

private theorem branch_preserves (s : CPU) :
    (execute copyBranch s).mem = s.mem ∧
      ∀ r, (execute copyBranch s).reg r = s.reg r := by
  rw [copy_branch_effect]
  by_cases zero : s.reg 7#5 = 0#64
  · rw [if_pos zero]
    exact ⟨Crypto.RISCV64.memory_advance _ _, Crypto.RISCV64.reg_advance _ _⟩
  · rw [if_neg zero]
    exact ⟨Eq.refl s.mem, register_projection s _ s.mem⟩

private theorem branch_pc (s t : CPU) (pc : t.pc = s.pc + 14#64) (count : t.reg 7#5 = s.reg 7#5 - 1#64) :
    (execute copyBranch t).pc = (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) := by
  rw [copy_branch_effect]
  by_cases last : s.reg 7#5 = 1#64
  · have zero : t.reg 7#5 = 0#64 := by rw [count, last]; decide +kernel
    rw [if_pos zero, if_pos last]
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · have positive : t.reg 7#5 ≠ 0#64 := by
      rw [count]
      intro zero
      exact last (decrement_zero _ zero)
    rw [if_neg positive, if_neg last]
    change t.pc + (-14#64) = _
    rw [pc, BitVec.add_assoc, show 14#64 + (-14#64) = 0#64 by decide +kernel, BitVec.add_zero]

set_option maxRecDepth 8192 in
theorem copy_word_effect (s : CPU) :
    let out := execute copyWord s
    out.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) ∧
    out.reg 29#5 = s.reg 29#5 + 8#64 ∧ out.reg 30#5 = s.reg 30#5 + 8#64 ∧
    out.reg 7#5 = s.reg 7#5 - 1#64 ∧ out.pc = (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) := by
  rw [copy_split, execute_append]
  obtain ⟨memory, source, dest, count, pc⟩ := copy_body_effect s
  obtain ⟨sameMemory, sameRegs⟩ := branch_preserves (execute copyBody s)
  exact ⟨sameMemory.trans memory, (sameRegs _).trans source, (sameRegs _).trans dest,
    (sameRegs _).trans count, branch_pc s _ pc count⟩

end Crypto.BlsG1Neg.RISCV64
