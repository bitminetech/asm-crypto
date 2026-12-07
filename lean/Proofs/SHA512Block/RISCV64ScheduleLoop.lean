import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64ScheduleWord
import Proofs.SHA512Block.RISCV64CounterEdge

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Instruction Width Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.Reference.SHA512Block (smallSigma0 smallSigma1 Word)

def scheduleValue (m : Memory) (a : Addr) : Word :=
  smallSigma1 (m.read64 (a - 16#64)) + m.read64 (a - 56#64) +
    smallSigma0 (m.read64 (a - 120#64)) + m.read64 (a - 128#64)

def extendMemorySchedule : Nat → Memory → Addr → Memory
  | 0, m, _ => m
  | n + 1, m, a => extendMemorySchedule n (m.write64 a (scheduleValue m a)) (a + 8#64)

def scheduleAdvance : Op := scalar (.addi 25 25 8#64) 2

def scheduleIteration : List Op :=
  scheduleWordCode ++ (scheduleAdvance :: countdownCode 28#5 (-0x66#64))

def scheduleIterationImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 31).take 29

set_option maxRecDepth 8192 in
theorem scheduleIteration_decodes :
    scheduleIterationImage.mapM decodeChunk =
      some scheduleIteration := by decide +kernel

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem combine_reg (r : Reg) (s : CPU) (apart0 : r ≠ 5) (apart1 : r ≠ 6) :
    (execute scheduleCombine s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    simp only [Crypto.RISCV64.reg_zero]
  · simp only [scheduleCombine, execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put, if_neg zero, if_neg apart0, if_neg apart1]

private theorem scheduleWord_pc (s : CPU) :
    (execute scheduleWordCode s).pc = s.pc + 0x62#64 := by
  have width : (scheduleWordCode.map Op.width).sum = 0x62 := by decide +kernel
  rw [run_linear_pc _ _ (by decide +kernel), width]

set_option maxRecDepth 4096 in
private theorem scheduleWord_control (s : CPU) :
    let out := execute scheduleWordCode s
    out.reg 25#5 = s.reg 25#5 ∧ out.reg 28#5 = s.reg 28#5 := by
  have one25 (t : CPU) : (execute scheduleSigma1 t).reg 25#5 = t.reg 25#5 :=
    run_reg_kept _ _ _ (by decide +kernel)
  have two25 (t : CPU) : (execute scheduleSigma0 t).reg 25#5 = t.reg 25#5 :=
    run_reg_kept _ _ _ (by decide +kernel)
  have one28 (t : CPU) : (execute scheduleSigma1 t).reg 28#5 = t.reg 28#5 :=
    run_reg_kept _ _ _ (by decide +kernel)
  have two28 (t : CPU) : (execute scheduleSigma0 t).reg 28#5 = t.reg 28#5 :=
    run_reg_kept _ _ _ (by decide +kernel)
  simp only [scheduleWordCode, execute_append]
  exact ⟨(combine_reg _ _ (by decide) (by decide)).trans ((two25 _).trans (one25 _)),
    (combine_reg _ _ (by decide) (by decide)).trans ((two28 _).trans (one28 _))⟩

attribute [local irreducible] scheduleWordCode countdownCode

theorem scheduleIteration_effect (s : CPU) (n : Nat) (fit : n < 64)
    (count : s.reg 28#5 = BitVec.ofNat 64 (n + 1)) :
    let out := execute scheduleIteration s
    out.mem = s.mem.write64 (s.reg 25#5) (scheduleValue s.mem (s.reg 25#5)) ∧
      out.reg 25#5 = s.reg 25#5 + 8#64 ∧ out.reg 28#5 = BitVec.ofNat 64 n ∧
      out.pc = s.pc + (if n = 0 then 0x6a#64 else 0#64) := by
  let written := execute scheduleWordCode s
  let moved := scheduleAdvance.step written
  have movedShape : moved = (written.advance 2).put 25 (written.reg 25#5 + 8#64) := rfl
  have movedCount : moved.reg 28#5 = BitVec.ofNat 64 (n + 1) := by
    rw [movedShape]
    simpa (config := {decide := true}) using (scheduleWord_control s).2.trans count
  have movedPtr : moved.reg 25#5 = s.reg 25#5 + 8#64 := by
    have pointer : written.reg 25#5 = s.reg 25#5 := (scheduleWord_control s).1
    rw [movedShape]
    simpa (config := {decide := true}) using congrArg (· + 8#64) pointer
  have movedMem : moved.mem = s.mem.write64 (s.reg 25#5) (scheduleValue s.mem (s.reg 25#5)) := by
    rw [movedShape]
    exact scheduleWord_effect s
  have movedPC : moved.pc = s.pc + 0x64#64 := by
    rw [movedShape, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, scheduleWord_pc, BitVec.add_assoc]
    rfl
  have edge := countdown_effect moved 28#5 (-0x66#64) (by decide) n (by omega) movedCount
  have path : execute scheduleIteration s = execute (countdownCode 28#5 (-0x66#64)) moved := by
    rw [scheduleIteration, execute_append]
    rfl
  dsimp only
  rw [path, edge]
  by_cases final : n = 0
  · simp (config := {decide := true}) [final, movedMem, movedPtr, movedPC, BitVec.add_assoc]
  · simp only [if_neg final]
    let base := (moved.advance 2).put 28#5 (BitVec.ofNat 64 n)
    have observed : ({base with pc := base.pc - 0x66#64} : CPU).reg 25#5 = base.reg 25#5 := rfl
    have counter : ({base with pc := base.pc - 0x66#64} : CPU).reg 28#5 = base.reg 28#5 := rfl
    rw [← BitVec.sub_eq_add_neg, observed, counter]
    simp (config := {decide := true}) [base, movedMem, movedPtr, movedPC, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]


def runSchedule : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => runSchedule n (execute scheduleIteration s)

attribute [local irreducible] scheduleIteration

theorem runSchedule_effect (n : Nat) (s : CPU) (fit : n ≤ 64)
    (count : s.reg 28#5 = BitVec.ofNat 64 n) :
    let out := runSchedule n s
    out.mem = extendMemorySchedule n s.mem (s.reg 25#5) ∧
      out.reg 25#5 = s.reg 25#5 + wordOffset n ∧ out.reg 28#5 = 0#64 ∧
      out.pc = s.pc + (if n = 0 then 0#64 else 0x6a#64) := by
  induction n generalizing s with
  | zero => exact ⟨rfl, by simp [runSchedule, wordOffset], count, by simp [runSchedule]⟩
  | succ n ih =>
    let next := execute scheduleIteration s
    obtain ⟨mem, ptr, left, pc⟩ := scheduleIteration_effect s n (by omega) count
    have after := ih next (by omega) left
    change (runSchedule n next).mem = _ ∧ (runSchedule n next).reg 25#5 = _ ∧
      (runSchedule n next).reg 28#5 = _ ∧ (runSchedule n next).pc = _
    refine ⟨?_, ?_, after.2.2.1, ?_⟩
    · rw [after.1, mem, ptr]
      rfl
    · rw [after.2.1, ptr, BitVec.add_assoc]
      simp [wordOffset, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm]
    · rw [after.2.2.2, pc]
      by_cases endLoop : n = 0 <;> simp [endLoop]

end Crypto.SHA512Block.RISCV64
