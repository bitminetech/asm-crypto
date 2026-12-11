import Proofs.KzgFrAdd.ARMCode
import Proofs.ModularAdd.ARMSubtract

namespace Crypto.Kzg.FrAdd.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (subtract_with_borrow wordAt)
open Crypto.Kzg.FrSub.ARM64 (lowRegs highRegs)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

private theorem add_word_result (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 := (addWithCarry64_word a b carry).1

private theorem add_word_carry (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := (addWithCarry64_word a b carry).2

private theorem add_carry_only (carry : Bool) :
    (addWord 0#64 0#64 carry).1 = BitVec.ofNat 64 carry.toNat := by
  cases carry <;> decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem add_registers (s : Arm64.State) :
    let out := runDecoded addCode s
    let result := addLimbs (lowRegs s) (highRegs s)
    lowRegs out = result.1 ∧ out.readReg64 .x11 = BitVec.ofNat 64 result.2.toNat ∧
      out.pc = s.pc + 20#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [addCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
    lowRegs, highRegs, addLimbs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    add_carry_only, add_word_result, add_word_carry, BitVec.add_assoc]

private theorem sub_word_result (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).1 = (subWord a b (!noBorrow)).1 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!noBorrow)).1

private theorem sub_word_carry (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).2.c = !(subWord a b (!noBorrow)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!noBorrow)).2

private theorem write_pstate (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pstate = s.pstate := by
  cases r <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem subtract_registers (s : Arm64.State) :
    let out := runDecoded subtractCode s
    let result := subLimbs (lowRegs s) (highRegs s)
    lowRegs out = lowRegs s ∧ highRegs out = result.1 ∧
      out.pstate.c = !result.2 ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.pc + 20#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [subtractCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
    lowRegs, highRegs, subLimbs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.execMoveWide, Arm64.Reg.x0, write_pstate, sub_word_result, sub_word_carry, BitVec.add_assoc]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem select_registers (s : Arm64.State) :
    let out := runDecoded selectCode s
    lowRegs out = (if s.pstate.c then highRegs s else lowRegs s) ∧
      out.pc = s.pc + 16#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  cases c : s.pstate.c <;>
    simp (config := {decide := true}) [selectCode, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, lowRegs, highRegs,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, write_pstate, c, BitVec.add_assoc]

open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)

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
theorem finish_effect (s : Arm64.State) (write : WriteBlock s.mem (s.readReg64 .x2)) :
    let out := runDecoded armFinish s
    out.mem = writeLimbs s.mem (s.readReg64 .x2) (lowRegs s) ∧ out.status = s.status ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [armFinish, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    writeLimbs, writeWords, wordAt, lowRegs, BitVec.add_assoc,
    write.first, write.second, write.third, write.fourth]

end Crypto.Kzg.FrAdd.ARM64
