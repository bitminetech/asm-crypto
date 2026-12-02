import Proofs.AES128CTR.ARM64ExpandWord

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Keccak256.ARM64 (decodeChunk)

def expansionPreviousCode : List Arm64.Instr :=
  [.addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 2,
    .ldr .W32 .W32 false .x23 (.UnscaledOffset .x9 (-4#64))]

def expansionSelectCode : List Arm64.Instr :=
  [.logicalImm .W64 .ANDS .xzr .x21 3#64, .bCond .NE 72#64]

def expansionRotate : Arm64.Instr := .extr .W32 .x23 .x23 .x23 8

theorem expansion_prefix_bound :
    ((expandInstructions.drop (0x38 / 4)).take 5).mapM decodeChunk =
      some (expansionPreviousCode ++ expansionSelectCode ++ [expansionRotate]) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem expansion_previous_effect (s : Arm64.State)
    (readable : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true) :
    let out := runDecoded expansionPreviousCode s
    out.readReg32 .x23 = s.mem.read32 (expansionWordAddress s - 4#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + 8#64 := by
  have permitted : s.mem.canRead (expansionWordAddress s + 18446744073709551612#64) 4 = true := by
    simpa [BitVec.sub_eq_add_neg] using readable
  have addr : runDecoded [.addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 2] s =
      (s.writeReg64 .x9 (expansionWordAddress s)).advancePC := by
    simp [runDecoded, expansionWordAddress, Arm64.execInstWithSvc, Arm64.execAddSubExt,
      Arm64.evalAddSub, Arm64.extendVal, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  have split : runDecoded expansionPreviousCode s =
      runDecoded [.ldr .W32 .W32 false .x23 (.UnscaledOffset .x9 (-4#64))]
        (runDecoded [.addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 2] s) := rfl
  rw [split, addr]
  simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.readReg32,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, BitVec.truncate_eq_setWidth, BitVec.sub_eq_add_neg, permitted, BitVec.add_assoc]

theorem expansion_select_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let out := runDecoded expansionSelectCode s
    out.pc = s.pc + (if i.val % 4 = 0 then 8#64 else 76#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  have bits : ∀ j : Fin 44, (BitVec.ofNat 64 j.val &&& 3#64) = 0#64 ↔ j.val % 4 = 0 := by
    decide +kernel
  by_cases rotated : i.val % 4 = 0 <;>
    simp [expansionSelectCode, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC, index, bits i, rotated, BitVec.add_assoc]

theorem expansion_rotate_effect (s : Arm64.State) :
    let out := runDecoded [expansionRotate] s
    out.readReg32 .x23 = (s.readReg32 .x23).rotateRight 8 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [expansionRotate, runDecoded, Arm64.execInstWithSvc,
    Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC]
  generalize s.regs.regs 23#5 = word
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight]
  have appended : ((word.setWidth 32 ++ word.setWidth 32) : BitVec 64).getLsbD (8 + i) =
      (if 8 + i < 32 then (word.setWidth 32).getLsbD (8 + i) else (word.setWidth 32).getLsbD (8 + i - 32)) :=
    BitVec.getLsbD_append
  rw [appended]
  simp only [BitVec.getLsbD_setWidth]
  interval_cases i <;> rfl

end Crypto.AES128CTR.ARM64
