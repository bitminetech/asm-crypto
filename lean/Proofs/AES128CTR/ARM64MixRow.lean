import Proofs.AES128CTR.ARM64MixFinal
import Proofs.AES128CTR.ARM64RoundKey

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Keccak256.ARM64 (decodeChunk)

def mixRowIndex (s : Arm64.State) : BitVec 64 := s.readReg64 .x10
def mixRowAddress (s : Arm64.State) : BitVec 64 := mixBuffer s + mixRowIndex s
def mixRowScratch (s : Arm64.State) : BitVec 64 := s.sp + mixRowIndex s
def mixColumnMode (s : Arm64.State) : Bool := s.readReg64 .x2 != 0#64

def loadMixRow : Arm64.Instr := .ldr .W64 .X64 false .x11 (.RegOffset .x0 .x10 .UXTX 0)
def skipMixColumns : Arm64.Instr := .cbz .W64 false .x2 56#64
def saveMixScratch : Arm64.Instr := .str .X64 .x13 (.RegOffset .sp .x10 .UXTX 0)
def saveMixRow : Arm64.Instr := .str .X64 .x12 (.RegOffset .x0 .x10 .UXTX 0)

set_option maxRecDepth 4096 in
theorem row_steps_bound :
    ((mixInstructions.drop (0x18 / 4)).take 29).mapM decodeChunk =
      some ([loadMixRow] ++ shiftRowsCode ++ [skipMixColumns] ++ middleColumnsCode ++ [saveMixScratch, saveMixRow]) := by
  decide +kernel

def mixRowRegisters (s : Arm64.State) (i : Fin 11) : BitVec 64 :=
  s.readReg64 (.gpr (BitVec.ofNat 5 i.val))

structure MixRowFrame (s out : Arm64.State) : Prop where
  regs : mixRowRegisters out = mixRowRegisters s
  link : out.readReg64 .lr = s.readReg64 .lr
  stack : out.sp = s.sp
  status : out.status = s.status

theorem MixRowFrame.trans {a b c : Arm64.State} (ab : MixRowFrame a b) (bc : MixRowFrame b c) : MixRowFrame a c :=
  ⟨bc.regs.trans ab.regs, bc.link.trans ab.link, bc.stack.trans ab.stack, bc.status.trans ab.status⟩

theorem MixRowFrame.values {s out : Arm64.State} (frame : MixRowFrame s out) :
    mixRowAddress out = mixRowAddress s ∧ mixRowScratch out = mixRowScratch s ∧ mixColumnMode out = mixColumnMode s := by
  have base : mixBuffer out = mixBuffer s := congrFun frame.regs 0
  have index : mixRowIndex out = mixRowIndex s := congrFun frame.regs 10
  have mode : out.readReg64 .x2 = s.readReg64 .x2 := congrFun frame.regs 2
  refine ⟨?_, ?_, ?_⟩
  · rw [mixRowAddress, mixRowAddress, base, index]
  · rw [mixRowScratch, mixRowScratch, frame.stack, index]
  · rw [mixColumnMode, mixColumnMode, mode]

theorem MixRowFrame.masks {s out : Arm64.State} (frame : MixRowFrame s out) (masks : RowMasks s) : RowMasks out :=
  ⟨(congrFun frame.regs 3).trans masks.right4, (congrFun frame.regs 4).trans masks.left12,
    (congrFun frame.regs 5).trans masks.right8, (congrFun frame.regs 6).trans masks.left8,
    (congrFun frame.regs 7).trans masks.right12, (congrFun frame.regs 8).trans masks.left4⟩

theorem load_row_effect (s : Arm64.State) (read : s.mem.canRead (mixRowAddress s) 8 = true) :
    let out := runDecoded [loadMixRow] s
    out.readReg64 .x11 = s.mem.read64 (mixRowAddress s) ∧ MixRowFrame s out ∧
      out.mem = s.mem ∧ out.pc = s.pc + 4#64 := by
  simp [mixRowAddress, mixBuffer, mixRowIndex, Arm64.Reg.x0, Arm64.Reg.x10] at read
  have step : runDecoded [loadMixRow] s = (s.writeReg64 .x11 (s.mem.read64 (mixRowAddress s))).advancePC := by
    simp [loadMixRow, runDecoded, mixRowAddress, mixBuffer, mixRowIndex, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.Memory.readSized, Arm64.State.writeReg,
      Arm64.Reg.x0, Arm64.Reg.x10, Arm64.Reg.x11, read]
  rw [step]
  refine ⟨by simp [Arm64.Reg.x11], ⟨?_, rfl, rfl, rfl⟩, rfl, rfl⟩
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
theorem shift_middle_frames (s : Arm64.State) :
    MixRowFrame s (runDecoded shiftRowsCode s) ∧ MixRowFrame s (runDecoded middleColumnsCode s) := by
  refine ⟨⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩⟩
  all_goals
    funext i
    fin_cases i <;> rfl

theorem mix_branch_effect (s : Arm64.State) :
    let out := runDecoded [skipMixColumns] s
    out.pc = s.pc + (if mixColumnMode s then 4#64 else 56#64) ∧ MixRowFrame s out ∧
      out.mem = s.mem ∧ out.readReg64 .x12 = s.readReg64 .x12 := by
  have step : runDecoded [skipMixColumns] s = s.setPC (s.pc + (if mixColumnMode s then 4#64 else 56#64)) := by
    by_cases mode : s.readReg64 .x2 = 0#64 <;>
      simp [runDecoded, skipMixColumns, mixColumnMode, Arm64.execInstWithSvc, Arm64.State.readReg,
        Arm64.State.setPC, Arm64.State.advancePC, mode]
  rw [step]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem save_mix_row_effect (s : Arm64.State) (write : s.mem.canWrite (mixRowAddress s) 8 = true) :
    let out := runDecoded [saveMixRow] s
    out.mem = s.mem.write64 (mixRowAddress s) (s.readReg64 .x12) ∧ MixRowFrame s out ∧ out.pc = s.pc + 4#64 := by
  simp [mixRowAddress, mixBuffer, mixRowIndex, Arm64.Reg.x0, Arm64.Reg.x10] at write
  have step : runDecoded [saveMixRow] s =
      (s.setMem (s.mem.write64 (mixRowAddress s) (s.readReg64 .x12))).advancePC := by
    simp [saveMixRow, runDecoded, mixRowAddress, mixBuffer, mixRowIndex, Arm64.execInstWithSvc, Arm64.execStr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.x10, Arm64.Reg.x12, write]
  rw [step]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem save_mix_scratch_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (mixRowScratch s) 8 = true) :
    let out := runDecoded [saveMixScratch] s
    out.mem = s.mem.write64 (mixRowScratch s) (s.readReg64 .x13) ∧ MixRowFrame s out ∧
      out.readReg64 .x12 = s.readReg64 .x12 ∧ out.pc = s.pc + 4#64 := by
  simp [mixRowScratch, mixRowIndex, Arm64.Reg.x10] at write
  have step : runDecoded [saveMixScratch] s =
      (s.setMem (s.mem.write64 (mixRowScratch s) (s.readReg64 .x13))).advancePC := by
    simp [saveMixScratch, runDecoded, mixRowScratch, mixRowIndex, Arm64.execInstWithSvc, Arm64.execStr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.Memory.writeSized, Arm64.Reg.x10, Arm64.Reg.x13, aligned, write]
  rw [step]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

def mixRowResult (word : BitVec 64) (columns : Bool) : BitVec 64 × BitVec 64 :=
  let shifted := shiftRowsPlane word
  if columns then
    let t := shifted ^^^ rotateOne shifted
    (t, rotateOne shifted ^^^ rotateTwo t)
  else (shifted, 0)

structure MixRowAccess (s : Arm64.State) : Prop where
  masks : RowMasks s
  aligned : s.spAligned = true
  read : s.mem.canRead (mixRowAddress s) 8 = true
  write : s.mem.canWrite (mixRowAddress s) 8 = true
  scratch : mixColumnMode s = true → s.mem.canWrite (mixRowScratch s) 8 = true

def runMixRow (s : Arm64.State) : Arm64.State :=
  let shifted := runDecoded shiftRowsCode (runDecoded [loadMixRow] s)
  let branched := runDecoded [skipMixColumns] shifted
  let checked := if mixColumnMode s then runDecoded (middleColumnsCode ++ [saveMixScratch]) branched else branched
  runDecoded [saveMixRow] checked

attribute [local irreducible] shiftRowsCode middleColumnsCode

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem mix_row_effect (s : Arm64.State) (access : MixRowAccess s) :
    let out := runMixRow s
    let columns := mixColumnMode s
    let value := mixRowResult (s.mem.read64 (mixRowAddress s)) columns
    let mem := if columns then s.mem.write64 (mixRowScratch s) value.2 else s.mem
    out.mem = mem.write64 (mixRowAddress s) value.1 ∧ MixRowFrame s out ∧ out.pc = s.pc + 116#64 := by
  let loaded := runDecoded [loadMixRow] s
  let shifted := runDecoded shiftRowsCode loaded
  let branched := runDecoded [skipMixColumns] shifted
  obtain ⟨word, loadFrame, loadMem, loadPC⟩ := load_row_effect s access.read
  obtain ⟨row, shiftMem, _, _, shiftPC⟩ := shift_rows_effect loaded (loadFrame.masks access.masks)
  obtain ⟨branchPC, branchFrame, branchMem, branchWord⟩ := mix_branch_effect shifted
  have rowFrame : MixRowFrame s branched := (loadFrame.trans (shift_middle_frames loaded).1).trans branchFrame
  have value : branched.readReg64 .x12 = shiftRowsPlane (s.mem.read64 (mixRowAddress s)) := by
    rw [branchWord, row, word]
  have mem : branched.mem = s.mem := branchMem.trans (shiftMem.trans loadMem)
  have branchedMode : mixColumnMode shifted = mixColumnMode s := (loadFrame.trans (shift_middle_frames loaded).1).values.2.2
  by_cases columns : mixColumnMode s = true
  · let mixed := runDecoded middleColumnsCode branched
    obtain ⟨t, w, mixedMem, _, _, mixedPC⟩ := middle_columns_effect branched
    have mixedFrame := rowFrame.trans (shift_middle_frames branched).2
    have scratch : mixed.mem.canWrite (mixRowScratch mixed) 8 = true := by
      rw [mixedMem, mem, mixedFrame.values.2.1]
      exact access.scratch columns
    have aligned : mixed.spAligned = true := by
      change ((mixed.sp &&& 15#64) == 0#64) = true
      rw [mixedFrame.stack]
      exact access.aligned
    let saved := runDecoded [saveMixScratch] mixed
    obtain ⟨savedMem, savedFrame, savedWord, savedPC⟩ := save_mix_scratch_effect mixed aligned scratch
    have frame := mixedFrame.trans savedFrame
    have write : saved.mem.canWrite (mixRowAddress saved) 8 = true := by
      rw [frame.values.1, savedMem, mixedMem, mem, Crypto.ARM64.Imported.canWrite_write64]
      exact access.write
    obtain ⟨output, outputFrame, outputPC⟩ := save_mix_row_effect saved write
    simp only [runMixRow, columns, if_true, run_append, mixRowResult]
    refine ⟨?_, frame.trans outputFrame, ?_⟩
    · change (runDecoded [saveMixRow] saved).mem = _
      rw [output, frame.values.1, savedMem, mixedMem, mem, mixedFrame.values.2.1, savedWord, t, w, value]
    · change (runDecoded [saveMixRow] saved).pc = _
      rw [outputPC, savedPC, mixedPC, branchPC, branchedMode, columns, shiftPC, loadPC]
      simp [BitVec.add_assoc]
  · have write : branched.mem.canWrite (mixRowAddress branched) 8 = true := by
      rw [mem, rowFrame.values.1]
      exact access.write
    obtain ⟨output, outputFrame, outputPC⟩ := save_mix_row_effect branched write
    simp only [runMixRow, columns, Bool.false_eq_true, if_false, mixRowResult]
    refine ⟨?_, rowFrame.trans outputFrame, ?_⟩
    · change (runDecoded [saveMixRow] branched).mem = _
      rw [output, rowFrame.values.1, mem, value]
    · change (runDecoded [saveMixRow] branched).pc = _
      rw [outputPC, branchPC, branchedMode, shiftPC, loadPC]
      simp [columns, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
