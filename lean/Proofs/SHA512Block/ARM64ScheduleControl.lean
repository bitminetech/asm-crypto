import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64ScheduleWord

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

structure SchedulePointers (s out : Arm64.State) : Prop where
  hash : out.readReg64 .x0 = s.readReg64 .x0
  input : out.readReg64 .x1 = s.readReg64 .x1
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp

theorem SchedulePointers.trans {s m t : Arm64.State} (one : SchedulePointers s m)
    (two : SchedulePointers m t) : SchedulePointers s t :=
  ⟨two.hash.trans one.hash, two.input.trans one.input, two.blocks.trans one.blocks, two.stack.trans one.stack⟩

structure ScheduleWordFrame (s out : Arm64.State) : Prop extends SchedulePointers s out where
  count : out.readReg64 .x15 = s.readReg64 .x15

private theorem ScheduleWordFrame.trans {s m t : Arm64.State} (one : ScheduleWordFrame s m)
    (two : ScheduleWordFrame m t) : ScheduleWordFrame s t :=
  ⟨one.toSchedulePointers.trans two.toSchedulePointers, two.count.trans one.count⟩

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

private theorem late_frame (s : Arm64.State)
    (allowed : s.mem.canRead (scheduleCursor s - 16#64) 8 = true) :
    ScheduleWordFrame s (runDecoded lateSigma s) := by
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.sub_eq_add_neg] at allowed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [lateSigma, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.RegFile.write, Arm64.RegFile.read, Arm64.State.advancePC, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, allowed, BitVec.sub_eq_add_neg]

private theorem early_frame (s : Arm64.State)
    (allowed : s.mem.canRead (scheduleCursor s - 120#64) 8 = true) :
    ScheduleWordFrame s (runDecoded earlySigma s) := by
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.sub_eq_add_neg] at allowed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [earlySigma, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.RegFile.write, Arm64.RegFile.read, Arm64.State.advancePC, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, allowed, BitVec.sub_eq_add_neg]

private theorem write_frame (s : Arm64.State) (ready : ScheduleGrants s) :
    ScheduleWordFrame s (runDecoded scheduleWrite s) := by
  have other := ready.other
  have first := ready.first
  have output := ready.output
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.sub_eq_add_neg] at first other output
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [scheduleWrite, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.State.setMem,
      Arm64.State.advancePC, first, other, output, BitVec.sub_eq_add_neg]

def scheduleLatch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x15 .x15 1#12 false, .bCond .NE (-60#64)]
def scheduleLatchImage := (Crypto.SHA512Blocks.Image.ARM64.drop 25).take 2

theorem scheduleLatch_decodes :
    checkStraightLine (routineImage scheduleLatchImage) 0 scheduleLatch = true := by decide +kernel

def scheduleIteration := scheduleWordCode ++ scheduleLatch

private theorem countdownBranch (count : BitVec 64) :
    Arm64.ConditionHolds .NE (Arm64.AddWithCarry64 count (~~~1#64) true).2 =
      (count - 1#64 != 0#64) := by
  change (!((Arm64.AddWithCarry64 count (~~~1#64) true).1 == 0#64)) = _
  rw [addWithCarry64_sub]
  rfl

theorem scheduleLatch_effect (s : Arm64.State) :
    let out := runDecoded scheduleLatch s
    out.readReg64 .x15 = s.readReg64 .x15 - 1#64 ∧
      out.pc = s.pc + (if s.readReg64 .x15 = 1#64 then 8#64 else -56#64) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ SchedulePointers s out := by
  let val := s.readReg64 .x15
  let ps := (Arm64.AddWithCarry64 val (~~~1#64) true).2
  let mid := ((s.writeReg64 .x15 (val - 1#64)).setPState ps).advancePC
  have insn : Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .x15 .x15 1#12 false) s = mid := by
    change ((s.writeReg64 .x15 (Arm64.AddWithCarry64 val (~~~1#64) true).1).setPState ps).advancePC = mid
    rw [addWithCarry64_sub]
  have shape : runDecoded scheduleLatch s = if Arm64.ConditionHolds .NE ps then
      mid.setPC (mid.pc + (-60#64)) else mid.advancePC := by
    unfold scheduleLatch
    simp only [runDecoded, insn]
    rfl
  have cmp : Arm64.ConditionHolds .NE ps = decide (val ≠ 1#64) := by
    rw [show ps = _ from rfl, countdownBranch]
    have bridge (w : BitVec 64) : (w - 1#64 != 0#64) = decide (w ≠ 1#64) := by
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne, BitVec.sub_eq_iff_eq_add]
    exact bridge val
  dsimp only
  rw [shape, cmp]
  by_cases terminal : val = 1#64
  · have equal : s.readReg64 .x15 = 1#64 := terminal
    have done : decide (val ≠ 1#64) = false := decide_eq_false (fun h => h terminal)
    simp only [done, Bool.false_eq_true, if_false, equal, if_true]
    refine ⟨?_, by simp [mid, Arm64.State.advancePC, Arm64.State.setPState,
      Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc], rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    change val - 1#64 = _
    rw [terminal]
  · have neq : s.readReg64 .x15 ≠ 1#64 := terminal
    have loop : decide (val ≠ 1#64) = true := decide_eq_true terminal
    simp only [loop, if_true, neq, if_false]
    exact ⟨rfl, by simp [mid, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc], rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem scheduleFrame (s : Arm64.State) (ready : ScheduleGrants s) :
    ScheduleWordFrame s (runDecoded scheduleWordCode s) := by
  let middle := runDecoded lateSigma s
  let almost := runDecoded earlySigma middle
  have first := sigma_late s ready.late
  have memory : middle.mem = s.mem := first.2.1
  have pointer : scheduleCursor middle = scheduleCursor s := first.2.2.1
  have allowed : middle.mem.canRead (scheduleCursor middle - 120#64) 8 = true := by
    rw [memory, pointer]
    exact ready.early
  have second := sigma_early middle allowed
  have usableMem : almost.mem = s.mem := second.2.1.trans memory
  have usablePtr : scheduleCursor almost = scheduleCursor s := second.2.2.1.trans pointer
  have usable : ScheduleGrants almost := by
    constructor <;> rw [usableMem, usablePtr]
    · exact ready.late
    · exact ready.early
    · exact ready.other
    · exact ready.first
    · exact ready.output
  simp only [scheduleWordCode, run_append]
  exact ((late_frame s ready.late).trans (early_frame middle allowed)).trans (write_frame almost usable)

structure ScheduleIterationView (s out : Arm64.State) : Prop where
  word : out.mem = s.mem.write64 (scheduleCursor s) (totalScheduleWord s)
  pointer : scheduleCursor out = scheduleCursor s + 8#64
  count : out.readReg64 .x15 = s.readReg64 .x15 - 1#64
  pc : out.pc = s.pc + (if s.readReg64 .x15 = 1#64 then 64#64 else 0#64)
  status : out.status = s.status
  frame : SchedulePointers s out

private theorem latchKeepsCursor (s : Arm64.State) :
    scheduleCursor (runDecoded scheduleLatch s) = scheduleCursor s := by
  simp (config := {decide := true}) [scheduleCursor, scheduleLatch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.RegFile.read, Arm64.RegFile.write]
  split <;> rfl

attribute [local irreducible] runDecoded

theorem scheduleIteration_effect (s : Arm64.State) (ready : ScheduleGrants s) :
    ScheduleIterationView s (runDecoded scheduleIteration s) := by
  let done := runDecoded scheduleWordCode s
  have frame := scheduleFrame s ready
  have word := scheduleWord_effect s ready
  have gate := scheduleLatch_effect done
  rw [scheduleIteration, run_append]
  refine ⟨gate.2.2.1.trans word.memory, (latchKeepsCursor done).trans word.pointer,
    gate.1.trans (congrArg (· - 1#64) frame.count), ?_, gate.2.2.2.1.trans word.status,
    frame.toSchedulePointers.trans gate.2.2.2.2⟩
  rw [gate.2.1, show done.pc = _ from word.pc, show done.readReg64 .x15 = _ from frame.count,
    BitVec.add_assoc]
  split <;> rfl

end Crypto.SHA512Block.ARM64
