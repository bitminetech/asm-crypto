import Proofs.BlsFpSqrt.RISCVCompareSeries

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute scalar decodeChunk)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpNeg.ARM64 (readWords)

def reject : Op := scalar (.branch .ne 5 0 60#64) 4

theorem reject_checked : statusBranch.mapM decodeChunk = some [reject] := by decide +kernel

def compareStart (s : CPU) : CPU := execute compareHead s

structure Started (s out : CPU) : Prop where
  pc : out.pc = s.pc + 10#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  savedOutput : out.reg 9#5 = s.reg 9#5
  savedInput : out.reg 18#5 = s.reg 18#5
  returnAddress : out.reg 1#5 = s.reg 1#5
  left : out.reg 29#5 = s.reg 2#5 + 48#64
  right : out.reg 30#5 = s.reg 18#5
  count : out.reg 7#5 = 6#64
  seed : out.reg 5#5 = 0#64

theorem compare_start (s : CPU) : Started s (compareStart s) := by
  constructor <;>
    simp (config := {decide := true}) [compareStart, compareHead, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_zero, BitVec.add_assoc]

def equalLimbs (s : CPU) : Bool :=
  (readWords s.mem (s.reg 2#5 + 48#64)).value == (readWords s.mem (s.reg 18#5)).value

def chosen (s : CPU) : CPU := reject.step (execute (repetitions 6) (compareStart s))

theorem chosen_code (s : CPU) : execute (compareHead ++ (repetitions 6 ++ [reject])) s = chosen s := by
  unfold chosen compareStart
  have single (v : CPU) : execute [reject] v = reject.step v := rfl
  rw [execute_append, execute_append, single]

theorem reject_effect (s : CPU) :
    reject.step s = ⟨s.pc + (if s.reg 5#5 = 0#64 then 4#64 else 60#64), s.regs, s.mem⟩ := by
  change (if s.reg 5#5 != s.reg 0#5 then ⟨s.pc + 60#64, s.regs, s.mem⟩ else s.advance 4) = _
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  rw [zero]
  by_cases h : s.reg 5#5 = 0#64 <;> simp [h, Crypto.RISCV64.CPU.advance]

private theorem reject_reg (s : CPU) (r : Crypto.RISCV64.Reg) :
    (reject.step s).reg r = s.reg r := by rw [reject_effect]; rfl

private theorem reject_mem (s : CPU) : (reject.step s).mem = s.mem := by
  rw [reject_effect]

private theorem reject_pc (s : CPU) :
    (reject.step s).pc = s.pc + (if s.reg 5#5 = 0#64 then 4#64 else 60#64) := by
  rw [reject_effect]

structure Decided (s out : CPU) : Prop where
  pc : out.pc = s.pc + (if equalLimbs s then 40#64 else 96#64)
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  savedOutput : out.reg 9#5 = s.reg 9#5
  savedInput : out.reg 18#5 = s.reg 18#5
  returnAddress : out.reg 1#5 = s.reg 1#5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem decide_words (s : CPU) : Decided s (chosen s) := by
  have entry := compare_start s
  let mid := execute (repetitions 6) (compareStart s)
  have compared := scan_six (compareStart s) entry.count
  have pc : mid.pc = s.pc + 36#64 := by
    rw [compared.pc, entry.pc]
    simp [BitVec.add_assoc]
  have equal : mid.reg 5#5 = 0#64 ↔ equalLimbs s = true := by
    rw [compared.difference, entry.memory, entry.left, entry.right, entry.seed, accumulate_six]
    exact (differences_zero _ _).trans beq_iff_eq.symm
  change Decided s (reject.step mid)
  constructor
  · rw [reject_pc, pc, if_congr equal rfl rfl]
    cases equalLimbs s <;> simp [BitVec.add_assoc]
  · rw [reject_mem]; exact compared.memory.trans entry.memory
  · rw [reject_reg]; exact compared.stack.trans entry.stack
  · rw [reject_reg]; exact compared.destination.trans entry.savedOutput
  · rw [reject_reg]; exact compared.source.trans entry.savedInput
  · rw [reject_reg]; exact compared.link.trans entry.returnAddress

end Crypto.BlsFpSqrt.RISCV64
