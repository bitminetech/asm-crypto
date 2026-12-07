import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64FirstRound

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (Word smallSigma0 smallSigma1)

def scheduleCursor (s : Arm64.State) := s.readReg64 .x4

def scheduleRead (s : Arm64.State) (behind : Word) := s.mem.read64 (scheduleCursor s - behind)

def lateSigma : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x14 (.UnscaledOffset .x4 (-16#64)), .extr .W64 .x16 .x14 .x14 19,
    .logicalShift .W64 .EOR .x16 .x16 .x14 .ROR 61,
    .logicalShift .W64 .EOR .x16 .x16 .x14 .LSR 6]

def earlySigma : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x14 (.UnscaledOffset .x4 (-120#64)), .extr .W64 .x17 .x14 .x14 1,
    .logicalShift .W64 .EOR .x17 .x17 .x14 .ROR 8,
    .logicalShift .W64 .EOR .x17 .x17 .x14 .LSR 7]

def scheduleWrite : List Arm64.Instr :=
  [.addSubShift .W64 .ADD .x16 .x16 .x17 .LSL 0,
    .ldr .W64 .X64 false .x14 (.UnscaledOffset .x4 (-56#64)),
    .addSubShift .W64 .ADD .x16 .x16 .x14 .LSL 0,
    .ldr .W64 .X64 false .x14 (.UnscaledOffset .x4 (-128#64)),
    .addSubShift .W64 .ADD .x16 .x16 .x14 .LSL 0,
    .str .X64 .x16 (.PostIndex .x4 8#64)]

def scheduleWordCode := lateSigma ++ earlySigma ++ scheduleWrite

def scheduleWordImage := (Crypto.SHA512Blocks.Image.ARM64.drop 11).take 14

theorem scheduleWord_decodes :
    checkStraightLine (routineImage scheduleWordImage) 0 scheduleWordCode = true := by decide +kernel

structure ScheduleGrants (s : Arm64.State) : Prop where
  late : s.mem.canRead (scheduleCursor s - 16#64) 8 = true
  early : s.mem.canRead (scheduleCursor s - 120#64) 8 = true
  other : s.mem.canRead (scheduleCursor s - 56#64) 8 = true
  first : s.mem.canRead (scheduleCursor s - 128#64) 8 = true
  output : s.mem.canWrite (scheduleCursor s) 8 = true

private theorem extract19 (x : Word) :
    (((x ++ x) : BitVec 128) >>> (19 : Nat)).truncate 64 = x.rotateRight 19 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight_of_lt (by decide)]
  by_cases low : i < 64 - 19
  · simp [inside, low, Nat.add_comm]
  · have outside : ¬i + 19 < 64 := by omega
    have index : i + 19 - 64 = i - (64 - 19) := by omega
    simp [inside, low, outside, index, Nat.add_comm]

private theorem extract1 (x : Word) :
    (((x ++ x) : BitVec 128) >>> (1 : Nat)).truncate 64 = x.rotateRight 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight_of_lt (by decide)]
  by_cases low : i < 64 - 1
  · simp [inside, low, Nat.add_comm]
  · have outside : ¬i + 1 < 64 := by omega
    have index : i + 1 - 64 = i - (64 - 1) := by omega
    simp [inside, low, outside, index, Nat.add_comm]

theorem sigma_late (s : Arm64.State) (allow : s.mem.canRead (scheduleCursor s - 16#64) 8 = true) :
    let out := runDecoded lateSigma s
    out.readReg64 .x16 = smallSigma1 (scheduleRead s 16#64) ∧ out.mem = s.mem ∧
      scheduleCursor out = scheduleCursor s ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    ↓reduceIte, BitVec.sub_eq_add_neg] at allow
  simp (config := {decide := true}) [lateSigma, scheduleCursor, scheduleRead, smallSigma1,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.readReg, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    extract19, allow, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sigma_early (s : Arm64.State) (allow : s.mem.canRead (scheduleCursor s - 120#64) 8 = true) :
    let out := runDecoded earlySigma s
    out.readReg64 .x17 = smallSigma0 (scheduleRead s 120#64) ∧ out.mem = s.mem ∧
      scheduleCursor out = scheduleCursor s ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status ∧
      out.readReg64 .x16 = s.readReg64 .x16 := by
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    ↓reduceIte, BitVec.sub_eq_add_neg] at allow
  simp (config := {decide := true}) [earlySigma, scheduleCursor, scheduleRead, smallSigma0,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.readReg, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    extract1, allow, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def totalScheduleWord (s : Arm64.State) :=
  smallSigma1 (scheduleRead s 16#64) + scheduleRead s 56#64 +
    smallSigma0 (scheduleRead s 120#64) + scheduleRead s 128#64

private theorem write_effect (s : Arm64.State)
    (other : s.mem.canRead (scheduleCursor s - 56#64) 8 = true)
    (first : s.mem.canRead (scheduleCursor s - 128#64) 8 = true)
    (output : s.mem.canWrite (scheduleCursor s) 8 = true) :
    let out := runDecoded scheduleWrite s
    out.mem = s.mem.write64 (scheduleCursor s)
      (s.readReg64 .x16 + s.readReg64 .x17 + scheduleRead s 56#64 + scheduleRead s 128#64) ∧
      scheduleCursor out = scheduleCursor s + 8#64 ∧ out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    ↓reduceIte, BitVec.sub_eq_add_neg] at other first output
  simp (config := {decide := true}) [scheduleWrite, scheduleCursor, scheduleRead, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, Arm64.State.setMem, Arm64.State.readReg,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    addWithCarry64_add, first, other, output, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

structure ScheduleWordEffect (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write64 (scheduleCursor s) (totalScheduleWord s)
  pointer : scheduleCursor out = scheduleCursor s + 8#64
  pc : out.pc = s.pc + 56#64
  status : out.status = s.status

private theorem scheduleOrder (a b c d : Word) : a + b + c + d = a + c + b + d := by
  ac_rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scheduleWord_effect (s : Arm64.State) (ready : ScheduleGrants s) :
    ScheduleWordEffect s (runDecoded scheduleWordCode s) := by
  let m := runDecoded lateSigma s
  let n := runDecoded earlySigma m
  have late := sigma_late s ready.late
  have mMem : m.mem = s.mem := late.2.1
  have mPtr : scheduleCursor m = scheduleCursor s := late.2.2.1
  have early := sigma_early m (by rw [mMem, mPtr]; exact ready.early)
  have nMem : n.mem = s.mem := early.2.1.trans mMem
  have nPtr : scheduleCursor n = scheduleCursor s := early.2.2.1.trans mPtr
  have write := write_effect n (by rw [nMem, nPtr]; exact ready.other)
    (by rw [nMem, nPtr]; exact ready.first) (by rw [nMem, nPtr]; exact ready.output)
  simp only [scheduleWordCode, run_append]
  refine ⟨?_, write.2.1.trans (congrArg (· + 8#64) nPtr), ?_,
    write.2.2.2.trans (early.2.2.2.2.1.trans late.2.2.2.2)⟩
  · have val0 : n.readReg64 .x17 = smallSigma0 (scheduleRead m 120#64) := early.1
    have val1 : n.readReg64 .x16 = smallSigma1 (scheduleRead s 16#64) := early.2.2.2.2.2.trans late.1
    rw [write.1, nMem, nPtr, val0, val1, scheduleRead, scheduleRead, scheduleRead,
      mMem, mPtr, totalScheduleWord]
    simp only [scheduleRead, nMem, nPtr]
    exact congrArg (s.mem.write64 (scheduleCursor s)) (scheduleOrder _ _ _ _)
  · rw [write.2.2.1, show n.pc = _ from early.2.2.2.1, show m.pc = _ from late.2.2.2.1,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.SHA512Block.ARM64
