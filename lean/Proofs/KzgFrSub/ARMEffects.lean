import Models.KzgFrSubImage
import Proofs.KzgFrSub.Limbs
import Proofs.ModularAdd.ARMMemory
import Proofs.Keccak256.ARM64Code

namespace Crypto.Kzg.FrSub.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word run_append)

def lowRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6⟩

def highRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x7, s.readReg64 .x8, s.readReg64 .x9, s.readReg64 .x10⟩

def armInputs : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0),
   .ldp .W64 false .x5 .x6 (.Offset .x0 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 0),
   .ldp .W64 false .x9 .x10 (.Offset .x1 16)]

def locateModulus : List Arm64.Instr :=
  [.adr false .x12 (BitVec.ofNat 64 (arm64ModulusOffset - 36))]

def armModulus : List Arm64.Instr :=
  [.ldp .W64 false .x7 .x8 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x12 16)]

def armFinish : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x2 0),
   .stp .W64 .x5 .x6 (.Offset .x2 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def differences : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .SUBS .x4 .x4 .x8,
   .addSubCarry .W64 .SUBS .x5 .x5 .x9,
   .addSubCarry .W64 .SUBS .x6 .x6 .x10,
   .addSubCarry .W64 .SUB .x11 .xzr .xzr]

def maskModulus : List Arm64.Instr :=
  [.logicalShift .W64 .AND .x7 .x7 .x11 .LSL 0,
   .logicalShift .W64 .AND .x8 .x8 .x11 .LSL 0,
   .logicalShift .W64 .AND .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 .x11 .LSL 0]

def corrections : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .x8,
   .addSubCarry .W64 .ADDS .x5 .x5 .x9,
   .addSubCarry .W64 .ADD .x6 .x6 .x10]

private theorem sub_value (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).1

private theorem sub_carry (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).2

private theorem borrow_mask (carry : Bool) :
    (Arm64.AddWithCarry64 0#64 18446744073709551615#64 carry).1 =
      if carry then 0#64 else 18446744073709551615#64 := by cases carry <;> decide

private theorem mask_from_no_borrow (borrow : Bool) :
    (if borrow = false then (0 : Word) else 18446744073709551615#64) =
      (if borrow then 18446744073709551615#64 else 0#64) := by cases borrow <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem subtract_registers (s : Arm64.State) :
    let result := subLimbs (lowRegs s) (highRegs s)
    let out := runDecoded differences s
    lowRegs out = result.1 ∧
      out.readReg64 .x11 = (if result.2 then 18446744073709551615#64 else 0#64) ∧
      out.status = s.status ∧ out.mem = s.mem ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [differences, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, lowRegs, highRegs, subLimbs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, borrow_mask, sub_value, sub_carry]
  exact mask_from_no_borrow _

def zeroWords : Words := ⟨0, 0, 0, 0⟩

private theorem full_mask (w : Word) : w &&& 18446744073709551615#64 = w := by bv_kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem masked_modulus (s : Arm64.State) (borrow : Bool)
    (mask : s.readReg64 .x11 = if borrow then 18446744073709551615#64 else 0#64) :
    let out := runDecoded maskModulus s
    lowRegs out = lowRegs s ∧ highRegs out = (if borrow then highRegs s else zeroWords) ∧
      out.status = s.status ∧ out.mem = s.mem ∧ out.sp = s.sp := by
  cases borrow <;> simp (config := {decide := true}) [maskModulus, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, lowRegs, highRegs, zeroWords, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, mask, full_mask]

private theorem add_value (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 := (addWithCarry64_word a b carry).1

private theorem add_carry (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := (addWithCarry64_word a b carry).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem correct_registers (s : Arm64.State) :
    let out := runDecoded corrections s
    lowRegs out = (addLimbs (lowRegs s) (highRegs s)).1 ∧ out.status = s.status ∧
      out.mem = s.mem ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [corrections, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, lowRegs, highRegs, addLimbs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, add_value, add_carry]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem load_inputs (s : Arm64.State)
    (left : ReadBlock s.mem (s.readReg64 .x0)) (right : ReadBlock s.mem (s.readReg64 .x1)) :
    let out := runDecoded armInputs s
    lowRegs out = readLimbs s.mem (s.readReg64 .x0) ∧
    highRegs out = readLimbs s.mem (s.readReg64 .x1) ∧ out.mem = s.mem ∧ out.status = s.status ∧
    out.sp = s.sp := by
  simp (config := {decide := true}) [armInputs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, trace_read_write_reg64,
    lowRegs, highRegs, readLimbs, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    left.first, left.second, left.third, left.fourth, right.first, right.second, right.third, right.fourth]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem load_modulus (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x12)) :
    let out := runDecoded armModulus s
    lowRegs out = lowRegs s ∧ highRegs out = readLimbs s.mem (s.readReg64 .x12) ∧
    out.readReg64 .x11 = s.readReg64 .x11 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [armModulus, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x12, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, trace_read_write_reg64,
    lowRegs, highRegs, readLimbs, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    read.first, read.second, read.third, read.fourth]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem finish_effect (s : Arm64.State) (write : WriteBlock s.mem (s.readReg64 .x2)) :
    let out := runDecoded armFinish s
    out.mem = writeLimbs s.mem (s.readReg64 .x2) (lowRegs s) ∧ out.status = s.status ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0 := by
  simp (config := {decide := true}) [armFinish, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.execMoveWide, Arm64.Reg.x0, Arm64.State.writeReg,
    writeLimbs, writeWords, wordAt, lowRegs, BitVec.add_assoc,
    write.first, write.second, write.third, write.fourth]

def code : List Arm64.Instr :=
  armInputs ++ differences ++ locateModulus ++ armModulus ++ maskModulus ++ corrections ++ armFinish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem decoded_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.Kzg.FrSub.ARM64
