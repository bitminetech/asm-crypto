import Proofs.KzgFrAdd.ARMCode
import Proofs.ModularAdd.ARMSubtract

namespace Crypto.Kzg.FrAdd.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (subtract_with_borrow)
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

private theorem sub_final (carry noBorrow : Bool) :
    (Arm64.AddWithCarry64 (BitVec.ofNat 64 carry.toNat) 18446744073709551615#64 noBorrow).2.c =
      decide ((!noBorrow).toNat ≤ carry.toNat) := by
  cases carry <;> cases noBorrow <;> decide

private theorem write_pstate (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pstate = s.pstate := by
  cases r <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem subtract_registers (s : Arm64.State) (carry : Bool)
    (highCarry : s.readReg64 .x11 = BitVec.ofNat 64 carry.toNat) :
    let out := runDecoded subtractCode s
    let result := subLimbs (lowRegs s) (highRegs s)
    lowRegs out = lowRegs s ∧ highRegs out = result.1 ∧
      out.pstate.c = decide (result.2.toNat ≤ carry.toNat) ∧
      out.pc = s.pc + 20#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [subtractCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
    lowRegs, highRegs, subLimbs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    highCarry, sub_final, sub_word_result, sub_word_carry, BitVec.add_assoc]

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

end Crypto.Kzg.FrAdd.ARM64
