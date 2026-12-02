import Proofs.AES128CTR.ARM64Entry
import Proofs.AES128CTR.ARM64EncryptControl
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canRead_write64)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals run_append)

private def move (d r : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR d .xzr r .LSL 0
private def constant (r : Arm64.Reg) (v : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ r v 0
private def stackAddress (r : Arm64.Reg) : Arm64.Instr := .addSubImm .W64 .ADD r .sp 0#12 false

def expandCallCode : List Arm64.Instr := [move .x0 .x19, stackAddress .x1, .bl 0x39c#64]

def ctrHeaderCode : List Arm64.Instr :=
  [constant .x9 24#16, .str .X64 .x9 (.Offset .x22 8), .str .X64 .x23 (.Offset .x22 16)]

def ctrHelperCallCode : List Arm64.Instr :=
  [stackAddress .x0, move .x1 .x20, .ldr .W64 .X64 false .x2 (.Offset .x21 8),
    .addSubShift .W64 .ADD .x2 .x21 .x2 .LSL 0, .addSubImm .W64 .ADD .x3 .x22 24#12 false,
    move .x4 .x23, constant .x5 0#16, .bl 0x470#64]

def ctrSuccessStatus : Arm64.Instr := constant .x0 0#16

set_option maxRecDepth 4096 in
theorem wrapper_success_bound :
    ((ctrInstructions.drop (0x4c / 4)).take 3).mapM decodeChunk = some expandCallCode ∧
    ((ctrInstructions.drop (0x58 / 4)).take 11).mapM decodeChunk = some (ctrHeaderCode ++ ctrHelperCallCode) ∧
    ctrInstructions[0x84 / 4]?.bind decodeChunk = some ctrSuccessStatus := by
  decide +kernel

theorem expand_call_effect (s : Arm64.State) :
    let out := runDecoded expandCallCode s
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.sp ∧
      out.pc = s.pc + 0x3a4#64 ∧ out.readReg64 .lr = s.pc + 12#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [expandCallCode, move, stackAddress, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

def headerBase (s : Arm64.State) : BitVec 64 := s.readReg64 .x22 + 8#64
def sourceOffsetAddr (s : Arm64.State) : BitVec 64 := s.readReg64 .x21 + 8#64
def outputHeader (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (headerBase s) (fun i => if i = 0 then 24#64 else s.readReg64 .x23) 2

set_option maxRecDepth 4096 in
theorem ctr_header_effect (s : Arm64.State)
    (offset : s.mem.canWrite (headerBase s) 8 = true) (count : s.mem.canWrite (headerBase s + 8#64) 8 = true) :
    let out := runDecoded ctrHeaderCode s
    out.mem = outputHeader s ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x23 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [headerBase, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at offset count
  simp (config := {decide := true}) [ctrHeaderCode, constant, runDecoded, outputHeader, headerBase, writeWords,
    Arm64.execInstWithSvc, Arm64.execStr, Arm64.execMoveWide, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, offset, count, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem ctr_helper_call_effect (s : Arm64.State) (offset : s.mem.canRead (sourceOffsetAddr s) 8 = true) :
    let out := runDecoded ctrHelperCallCode s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x20 ∧
      out.readReg64 .x2 = s.readReg64 .x21 + s.mem.read64 (sourceOffsetAddr s) ∧
      out.readReg64 .x3 = s.readReg64 .x22 + 24#64 ∧ out.readReg64 .x4 = s.readReg64 .x23 ∧
      out.readReg64 .x5 = 0#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + 0x48c#64 ∧ out.readReg64 .lr = s.pc + 32#64 := by
  simp (config := {decide := true}) [sourceOffsetAddr, Arm64.State.readReg64, Arm64.RegFile.read] at offset
  simp (config := {decide := true}) [ctrHelperCallCode, move, stackAddress, constant, sourceOffsetAddr, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.execAddSubShift,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.shiftVal, Arm64.shift64,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    addWithCarry64_add, offset, BitVec.add_assoc]

theorem ctr_status_effect (s : Arm64.State) :
    let out := runDecoded [ctrSuccessStatus] s
    out.readReg64 .x0 = 0#64 ∧ out.mem = s.mem ∧ out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [ctrSuccessStatus, constant, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC]

private def wrapperArguments (r : Nat) : Bool := decide (19 ≤ r ∧ r ≤ 23)

private theorem capacity_guard_keeps_arguments (s : Arm64.State) : RegisterFrame wrapperArguments s (runGuard s) := by
  unfold runGuard
  dsimp only
  have first := decoded_register_frame wrapperArguments capacityCheck s (by decide +kernel)
  split
  · exact first.trans (decoded_register_frame wrapperArguments countCheck _ (by decide +kernel))
  · exact first

theorem ctr_accepted_entry_effect (s : Arm64.State) (access : RejectionAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat) :
    let out := ctrCapacityBranch s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 ∧ out.readReg64 .x22 = s.readReg64 .x3 ∧
      out.readReg64 .x23 = inputCount s ∧ out.pc = s.pc + 0x4c#64 ∧ out.sp = savedFrame s - 704#64 ∧
      out.mem = frameMem s 96#64 ∧ out.status = s.status := by
  let entered := reserveLocals (enteredState s 96#64) ctrLocals
  let loaded := runDecoded entryArguments entered
  have mem : entered.mem = frameMem s 96#64 := rfl
  have keyReg : entered.readReg64 .x0 = s.readReg64 .x0 := rfl
  have counterReg : entered.readReg64 .x1 = s.readReg64 .x1 := rfl
  have sourceReg : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have targetReg : entered.readReg64 .x3 = s.readReg64 .x3 := rfl
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [mem, sourceReg]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have output : entered.mem.canRead (entered.readReg64 .x3) 8 = true := by
    rw [mem, targetReg]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have count : inputCount entered = inputCount s := by
    unfold inputCount
    rw [mem, sourceReg]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame j))
  have capacity : outputCapacity entered = outputCapacity s := by
    unfold outputCapacity
    rw [mem, targetReg]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame j))
  obtain ⟨key, block, src, dst, size, _, _, _, _, _, _⟩ := entry_arguments_effect entered input output
  obtain ⟨pc, _, bodyMem, stack, live⟩ := entry_capacity_effect entered input output
  have frame := capacity_guard_keeps_arguments loaded
  unfold ctrCapacityBranch
  rw [enter_caller s ctrLocals access.aligned access.frameAligned access.frameWrite]
  refine ⟨(frame.regs 19 (by decide)).trans (key.trans keyReg),
    (frame.regs 20 (by decide)).trans (block.trans counterReg), (frame.regs 21 (by decide)).trans (src.trans sourceReg),
    (frame.regs 22 (by decide)).trans (dst.trans targetReg), (frame.regs 23 (by decide)).trans (size.trans count),
    ?_, stack, bodyMem.trans mem, live⟩
  rw [pc, count, capacity, if_neg (Nat.not_lt.mpr room)]
  change s.pc + 28#64 + 4#64 + 44#64 = _
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.AES128CTR.ARM64
