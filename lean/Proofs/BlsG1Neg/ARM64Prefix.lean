import Proofs.BlsG1Neg.ARM64Call

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append)

def copyCoordinateWords (m : Arm64.Memory) (src dst : Word) :=
  writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 6

theorem grants_written {m : Arm64.Memory} {src dst : Word} (count : Nat) (base : Word)
    (words : Nat → Word) (grant : WordGrants m src dst count) (n : Nat) :
    WordGrants (writeWords m base words n) src dst count := by
  intro i inRange
  obtain ⟨read, write⟩ := grant i inRange
  exact ⟨writeWords_canRead _ _ _ _ _ _ read, by simp [write]⟩

def firstCopy (s : Arm64.State) : Arm64.State := runDecoded (copyCoordinate 0) (entered s)
def secondCopy (s : Arm64.State) : Arm64.State := runDecoded (copyCoordinate 96) (firstCopy s)

def prepared (s : Arm64.State) : Arm64.State := runDecoded beforeCall s

theorem arguments_effect (s : Arm64.State) :
    runDecoded arguments s = (s.writeReg64 .x0 (s.readReg64 .x20 + 48#64)
      |>.writeReg64 .x1 (s.readReg64 .x19 + 48#64) |>.setPC (s.pc + 8#64)) := by
  simp (config := {decide := true}) [arguments, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure Prepared {base : Word} (c : Invocation base) : Prop where
  firstMemory : (firstCopy c.cpu).mem = copyCoordinateWords (frameMem c.cpu 96#64)
    (coordinate (inputAddress c.cpu) 0) (coordinate (outputAddress c.cpu) 0)
  secondMemory : (secondCopy c.cpu).mem = copyCoordinateWords (firstCopy c.cpu).mem
    (coordinate (inputAddress c.cpu) 2) (coordinate (outputAddress c.cpu) 2)
  firstPc : (firstCopy c.cpu).pc = base + 68#64
  secondPc : (secondCopy c.cpu).pc = base + 100#64
  firstSp : (firstCopy c.cpu).sp = (frameRegion c.cpu).base
  secondSp : (secondCopy c.cpu).sp = (frameRegion c.cpu).base
  firstSrc : (firstCopy c.cpu).readReg64 .x19 = inputAddress c.cpu
  firstDst : (firstCopy c.cpu).readReg64 .x20 = outputAddress c.cpu
  memory : (prepared c.cpu).mem = (secondCopy c.cpu).mem
  src : (prepared c.cpu).readReg64 .x1 = coordinate (inputAddress c.cpu) 1
  dst : (prepared c.cpu).readReg64 .x0 = coordinate (outputAddress c.cpu) 1
  sp : (prepared c.cpu).sp = (frameRegion c.cpu).base
  pc : (prepared c.cpu).pc = base + BitVec.ofNat 64 arm64CallOffset
  live : (prepared c.cpu).status = .Running

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem prepared_call {base : Word} (c : Invocation base) : Prepared c := by
  let s := c.cpu
  let initial := entered s
  obtain ⟨src, dst, mem, stack, live, pc⟩ := entered_effect s
  have p0src : initial.readReg64 .x19 + (0 : BitVec 12).zeroExtend 64 = coordinate (inputAddress s) 0 := by
    rw [show initial.readReg64 .x19 = s.readReg64 .x0 from src]
    rfl
  have p0dst : initial.readReg64 .x20 + (0 : BitVec 12).zeroExtend 64 = coordinate (outputAddress s) 0 := by
    rw [show initial.readReg64 .x20 = s.readReg64 .x1 from dst]
    rfl
  have g₀ : WordGrants initial.mem (coordinate (inputAddress s) 0) (coordinate (outputAddress s) 0) 6 := by
    rw [show initial.mem = frameMem s 96#64 from mem, frameMem]
    exact grants_written _ _ _ (c.coordinateGrants 0) _
  have copiedFirst := copy_coordinate initial 0 (by rw [p0src]; exact coordinate_valid c.inputValid 0)
    (by rw [p0dst]; exact coordinate_valid c.outputValid 0)
    (by rw [p0src, p0dst]; exact c.coordinateDisjoint 0) (by rwa [p0src, p0dst])
  obtain ⟨data0, sp0, live0, pc0, src0, dst0⟩ := copiedFirst
  have firstMemory : (firstCopy s).mem = copyCoordinateWords (frameMem s 96#64)
      (coordinate (inputAddress s) 0) (coordinate (outputAddress s) 0) := by
    change (runDecoded (copyCoordinate 0) initial).mem = _
    rw [data0, p0src, p0dst, mem]
    rfl
  have p2src : (firstCopy s).readReg64 .x19 + (96 : BitVec 12).zeroExtend 64 = coordinate (inputAddress s) 2 := by
    change (runDecoded (copyCoordinate 0) initial).readReg64 .x19 + _ = _
    rw [src0, src]
    rfl
  have p2dst : (firstCopy s).readReg64 .x20 + (96 : BitVec 12).zeroExtend 64 = coordinate (outputAddress s) 2 := by
    change (runDecoded (copyCoordinate 0) initial).readReg64 .x20 + _ = _
    rw [dst0, dst]
    rfl
  have g₂ : WordGrants (firstCopy s).mem (coordinate (inputAddress s) 2) (coordinate (outputAddress s) 2) 6 := by
    rw [firstMemory, copyCoordinateWords, frameMem]
    exact grants_written _ _ _ (grants_written _ _ _ (c.coordinateGrants 2) _) _
  have copiedSecond := copy_coordinate (firstCopy s) 96 (by rw [p2src]; exact coordinate_valid c.inputValid 2)
    (by rw [p2dst]; exact coordinate_valid c.outputValid 2)
    (by rw [p2src, p2dst]; exact c.coordinateDisjoint 2) (by rwa [p2src, p2dst])
  obtain ⟨data2, sp2, live2, pc2, src2, dst2⟩ := copiedSecond
  have secondMemory : (secondCopy s).mem = copyCoordinateWords (firstCopy s).mem
      (coordinate (inputAddress s) 2) (coordinate (outputAddress s) 2) := by
    change (runDecoded (copyCoordinate 96) (firstCopy s)).mem = _
    rw [data2, p2src, p2dst]
    rfl
  have pointFirstPc : (firstCopy s).pc = base + 68#64 := by
    change (runDecoded (copyCoordinate 0) initial).pc = _
    rw [pc0, pc, c.pc, BitVec.add_assoc]
    rfl
  have pointSecondPc : (secondCopy s).pc = base + 100#64 := by
    change (runDecoded (copyCoordinate 96) (firstCopy s)).pc = _
    rw [pc2, pointFirstPc, BitVec.add_assoc]
    rfl
  have schedule : prepared s = runDecoded arguments (secondCopy s) := by
    unfold prepared beforeCall
    rw [run_append, run_append, run_append, enter_effect s c.stackAligned c.frameAligned c.frame_writes]
    rfl
  have argumentState := arguments_effect (secondCopy s)
  have actual : prepared c.cpu = _ := schedule.trans argumentState
  refine ⟨firstMemory, secondMemory, pointFirstPc, pointSecondPc, sp0.trans stack,
    sp2.trans (sp0.trans stack), src0.trans src, dst0.trans dst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [actual]
  · rfl
  · change (secondCopy s).readReg64 .x19 + 48#64 = _
    change (secondCopy s).readReg64 .x19 = (firstCopy s).readReg64 .x19 at src2
    rw [src2]
    change (runDecoded (copyCoordinate 0) initial).readReg64 .x19 + 48#64 = _
    rw [src0, src]
    rfl
  · change (secondCopy s).readReg64 .x20 + 48#64 = _
    change (secondCopy s).readReg64 .x20 = (firstCopy s).readReg64 .x20 at dst2
    rw [dst2]
    change (runDecoded (copyCoordinate 0) initial).readReg64 .x20 + 48#64 = _
    rw [dst0, dst]
    rfl
  · exact sp2.trans (sp0.trans stack)
  · change (secondCopy s).pc + 8#64 = _
    change (secondCopy s).pc = (firstCopy s).pc + 32#64 at pc2
    rw [pc2]
    change (runDecoded (copyCoordinate 0) initial).pc + 32#64 + 8#64 = _
    rw [pc0, pc, c.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact live2.trans (live0.trans (live.trans c.live))

end Crypto.BlsG1Neg.ARM64
