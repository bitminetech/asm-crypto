import Proofs.ChaCha20.ARM64Replay
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

inductive CopyWidth where
  | byte
  | word
  deriving DecidableEq

def CopyWidth.memoryWidth : CopyWidth → Arm64.MemWidth
  | .byte => .B8
  | .word => .X64

def CopyWidth.regWidth : CopyWidth → Arm64.Width
  | .byte => .W32
  | .word => .W64

def CopyWidth.bytes (width : CopyWidth) : Nat := width.memoryWidth.bytes

def CopyWidth.delta (width : CopyWidth) : BitVec 12 := BitVec.ofNat 12 width.bytes

def indexed (base : Arm64.Reg) : Arm64.AddrMode := .RegOffset base .x9 .UXTX 0

def xorSliceCode (width : CopyWidth) : List Arm64.Instr :=
  [.ldr width.regWidth width.memoryWidth false .x10 (indexed .x22),
   .ldr width.regWidth width.memoryWidth false .x11 (indexed .sp),
   .logicalShift width.regWidth .EOR .x10 .x10 .x11 .LSL 0,
   .str width.memoryWidth .x10 (indexed .x23),
   .addSubImm .W64 .ADD .x9 .x9 width.delta false]

def xorWordControl : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 64#12 false, .bCond .CC (-24#64)]

def xorByteControl : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0, .bCond .CC (-24#64)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem xor_slice_fragments :
    checkFragment (xorBodyOffset + 0x64) (xorSliceCode .word ++ xorWordControl) = true ∧
    checkFragment (xorBodyOffset + 0x94) (xorSliceCode .byte ++ xorByteControl) = true := by
  decide +kernel

def CopyWidth.resultMemory (width : CopyWidth) (m : Arm64.Memory) (src stream dst : Address) :
    Arm64.Memory :=
  let val := m.readSized width.memoryWidth false src ^^^ m.readSized width.memoryWidth false stream
  m.writeSized width.memoryWidth dst val

def sourceAddr (cpu : Arm64.State) := cpu.readReg64 .x22 + cpu.readReg64 .x9
def targetAddr (cpu : Arm64.State) := cpu.readReg64 .x23 + cpu.readReg64 .x9
def streamAddr (cpu : Arm64.State) := cpu.sp + cpu.readReg64 .x9

structure SliceEntry (width : CopyWidth) (cpu : Arm64.State) : Prop where
  aligned : cpu.spAligned = true
  source : cpu.mem.canRead (sourceAddr cpu) width.bytes = true
  stream : cpu.mem.canRead (streamAddr cpu) width.bytes = true
  target : cpu.mem.canWrite (targetAddr cpu) width.bytes = true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem xor_slice_effect (width : CopyWidth) (cpu : Arm64.State) (entry : SliceEntry width cpu) :
    let out := runDecoded (xorSliceCode width) cpu
    out.mem = width.resultMemory cpu.mem (sourceAddr cpu) (streamAddr cpu) (targetAddr cpu) ∧
    out.pc = cpu.pc + 20#64 ∧ out.status = cpu.status ∧ out.sp = cpu.sp ∧
    out.readReg64 .x9 = cpu.readReg64 .x9 + BitVec.ofNat 64 width.bytes ∧
    nonvolatile out = nonvolatile cpu := by
  obtain ⟨aligned, hs, hr, hw⟩ := entry
  cases width <;>
    simp only [sourceAddr, targetAddr, streamAddr, CopyWidth.bytes, CopyWidth.memoryWidth,
      Arm64.MemWidth.bytes, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x9] at hs hr hw
  all_goals
    simp (config := { decide := true }) [xorSliceCode, indexed, runDecoded, CopyWidth.memoryWidth,
      CopyWidth.regWidth, CopyWidth.bytes, CopyWidth.delta, CopyWidth.resultMemory, sourceAddr,
      targetAddr, streamAddr, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.evalLogical,
      Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.extendVal, Arm64.shiftVal, Arm64.shift64, Arm64.shift32,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg32, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x22,
      Arm64.Reg.x23, addWithCarry64_add, BitVec.truncate_eq_setWidth, aligned, hs, hr, hw, BitVec.add_assoc]

private theorem cmp_step (cpu : Arm64.State) (limit : Address) (code : List Arm64.Instr)
    (effect : runDecoded code cpu =
        let p := (Arm64.AddWithCarry64 (cpu.readReg64 .x9) (~~~limit) true).2
        (cpu.setPState p).setPC (cpu.pc + (if (cpu.readReg64 .x9).toNat < limit.toNat then -20#64 else 8#64))) :
    let out := runDecoded code cpu
    out.pc = cpu.pc + (if (cpu.readReg64 .x9).toNat < limit.toNat then -20#64 else 8#64) ∧
    out.sp = cpu.sp ∧ out.mem = cpu.mem ∧ out.status = cpu.status ∧
    nonvolatile out = nonvolatile cpu ∧ out.readReg64 .x9 = cpu.readReg64 .x9 := by
  rw [effect]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem word_control_effect (cpu : Arm64.State) :
    let out := runDecoded xorWordControl cpu
    out.pc = cpu.pc + (if (cpu.readReg64 .x9).toNat < 64 then -20#64 else 8#64) ∧
    out.sp = cpu.sp ∧ out.mem = cpu.mem ∧ out.status = cpu.status ∧
    nonvolatile out = nonvolatile cpu ∧ out.readReg64 .x9 = cpu.readReg64 .x9 := by
  apply cmp_step cpu 64#64
  have carry := carry64_sub_ge (cpu.readReg64 .x9) 64#64
  change (Arm64.AddWithCarry64 (cpu.readReg64 .x9) 0xffffffffffffffbf#64 true).2.c =
    decide (64 ≤ (cpu.readReg64 .x9).toNat) at carry
  by_cases test : (cpu.readReg64 .x9).toNat < 64
  · have noCarry : ¬64 ≤ (cpu.readReg64 .x9).toNat := by omega
    simp [xorWordControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds,
      Arm64.State.setPC, Arm64.State.advancePC, carry, noCarry, test, BitVec.add_assoc]
  · have yesCarry : 64 ≤ (cpu.readReg64 .x9).toNat := by omega
    simp [xorWordControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds,
      Arm64.State.setPC, Arm64.State.advancePC, carry, yesCarry, test, BitVec.add_assoc]

theorem byte_control_effect (cpu : Arm64.State) :
    let out := runDecoded xorByteControl cpu
    out.pc = cpu.pc + (if (cpu.readReg64 .x9).toNat < (cpu.readReg64 .x24).toNat then -20#64 else 8#64) ∧
    out.sp = cpu.sp ∧ out.mem = cpu.mem ∧ out.status = cpu.status ∧
    nonvolatile out = nonvolatile cpu ∧ out.readReg64 .x9 = cpu.readReg64 .x9 := by
  apply cmp_step cpu (cpu.readReg64 .x24)
  have carry := carry64_sub_ge (cpu.readReg64 .x9) (cpu.readReg64 .x24)
  by_cases test : (cpu.readReg64 .x9).toNat < (cpu.readReg64 .x24).toNat
  · have noCarry : ¬(cpu.readReg64 .x24).toNat ≤ (cpu.readReg64 .x9).toNat := by omega
    simp [xorByteControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
      Arm64.ConditionHolds, Arm64.State.setPC, Arm64.State.advancePC, carry, noCarry, test, BitVec.add_assoc]
  · have yesCarry : (cpu.readReg64 .x24).toNat ≤ (cpu.readReg64 .x9).toNat := by omega
    simp [xorByteControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
      Arm64.ConditionHolds, Arm64.State.setPC, Arm64.State.advancePC, carry, yesCarry, test, BitVec.add_assoc]

end Crypto.ChaCha20.ARM64
