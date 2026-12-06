import Proofs.BlsFpSqrt.RISCVCode
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk scalar)

def compareHead : List Op :=
  [scalar (.addi 29 2 48) 4, scalar (.add 30 0 18) 2,
   scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]

def compareData : List Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.load .double 28 30 0) 4,
   scalar (.xor 6 6 28) 4, scalar (.or 5 5 6) 4]

def compareCursors : List Op :=
  [scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2]

def continueScan : Op := scalar (.branch .ne 7 0 (-22#64)) 4

def scanStep : List Op := compareData ++ compareCursors ++ [continueScan]

theorem compare_shape :
    compare.mapM decodeChunk = some (compareHead ++ scanStep) := by
  decide +kernel

structure ComparedWord (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  source : t.reg 18#5 = s.reg 18#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc + 26#64 else s.pc
  left : t.reg 29#5 = s.reg 29#5 + 8#64
  right : t.reg 30#5 = s.reg 30#5 + 8#64
  count : t.reg 7#5 = s.reg 7#5 - 1#64
  difference : t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5))

@[local simp] private theorem zero_reg (s : CPU) : s.reg 0#5 = 0#64 :=
  Crypto.RISCV64.reg_zero s

def update : List Op := compareData ++ compareCursors

private theorem update_effect (s : CPU) :
    let t := execute update s
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧
      t.reg 18#5 = s.reg 18#5 ∧ t.reg 1#5 = s.reg 1#5 ∧ t.pc = s.pc + 22#64 ∧
      t.reg 29#5 = s.reg 29#5 + 8#64 ∧ t.reg 30#5 = s.reg 30#5 + 8#64 ∧
      t.reg 7#5 = s.reg 7#5 - 1#64 ∧
      t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) := by
  simp (config := {decide := true}) [update, compareData, compareCursors, execute,
    Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

private theorem branch_effect (s : CPU) :
    continueScan.step s =
      if s.reg 7#5 = 0#64 then s.advance 4 else ⟨s.pc + (-22#64), s.regs, s.mem⟩ := by
  change (if s.reg 7#5 != s.reg 0#5 then ⟨s.pc + (-22#64), s.regs, s.mem⟩ else s.advance 4) = _
  rw [zero_reg]
  by_cases stop : s.reg 7#5 = 0#64 <;> simp [stop]

private theorem branch_memory (s : CPU) : (continueScan.step s).mem = s.mem := by
  rw [branch_effect]
  split <;> rfl

private theorem branch_register (s : CPU) (r : BitVec 5) :
    (continueScan.step s).reg r = s.reg r := by
  have regs : (continueScan.step s).regs = s.regs := by
    rw [branch_effect]
    split <;> rfl
  simp only [Crypto.RISCV64.CPU.reg, regs]

private theorem branch_pc (s : CPU) :
    (continueScan.step s).pc = s.pc + (if s.reg 7#5 = 0#64 then 4#64 else -22#64) := by
  rw [branch_effect]
  split <;> rfl

private theorem execute_one (op : Op) (s : CPU) : execute [op] s = op.step s := rfl

attribute [local irreducible] execute update

theorem compare_word (s : CPU) : ComparedWord s (execute scanStep s) := by
  have sequence : scanStep = update ++ [continueScan] := by simp [scanStep, update, List.append_assoc]
  rw [sequence, Crypto.X25519.Add.RISCV64.execute_append, execute_one]
  obtain ⟨mem, stack, dst, src, link, pc, left, right, count, difference⟩ := update_effect s
  refine ⟨(branch_memory _).trans mem, (branch_register _ _).trans stack,
    (branch_register _ _).trans dst, (branch_register _ _).trans src,
    (branch_register _ _).trans link, ?_,
    (branch_register _ _).trans left, (branch_register _ _).trans right,
    (branch_register _ _).trans count, (branch_register _ _).trans difference⟩
  rw [branch_pc, pc, count]
  have stop : s.reg 7#5 - 1#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  by_cases last : s.reg 7#5 = 1#64 <;> simp [stop, last, BitVec.add_assoc]

end Crypto.BlsFpSqrt.RISCV64
