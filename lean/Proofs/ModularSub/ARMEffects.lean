import Models.ModularSubImage
import Proofs.ModularSub.LimbArithmetic
import Proofs.ModularAdd.ARMSerial

namespace Crypto.P256.ModSub.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (armInputs armModulus armFinish lowRegs highRegs)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word run_append)

def differences : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x4 .x4 .x8 .LSL 0,
   .addSubCarry .W64 .SUBS .x5 .x5 .x9,
   .addSubCarry .W64 .SUBS .x6 .x6 .x10,
   .addSubCarry .W64 .SUBS .x7 .x7 .x11,
   .addSubCarry .W64 .SUB .x12 .xzr .xzr]

def maskModulus : List Arm64.Instr :=
  [.logicalShift .W64 .AND .x8 .x8 .x12 .LSL 0,
   .logicalShift .W64 .AND .x9 .x9 .x12 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .AND .x11 .x11 .x12 .LSL 0]

def corrections : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x4 .x4 .x8 .LSL 0,
   .addSubCarry .W64 .ADDS .x5 .x5 .x9,
   .addSubCarry .W64 .ADDS .x6 .x6 .x10,
   .addSubCarry .W64 .ADD .x7 .x7 .x11]

def code : List Arm64.Instr := armInputs ++ differences ++ armModulus ++ maskModulus ++ corrections ++ armFinish

def decode := Crypto.Keccak256.ARM64.decodeChunk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem decoded_exact : instructions.mapM decode = some code := by decide +kernel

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
      out.readReg64 .x12 = (if result.2 then 18446744073709551615#64 else 0#64) ∧
      out.status = s.status ∧ out.mem = s.mem ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [differences, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, lowRegs, highRegs, subLimbs, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, borrow_mask, sub_value, sub_carry]
  exact mask_from_no_borrow _

private def zeroWords : Words := ⟨0, 0, 0, 0⟩

private theorem full_mask (w : Word) : w &&& 18446744073709551615#64 = w := by bv_kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem masked_modulus (s : Arm64.State) (borrow : Bool)
    (mask : s.readReg64 .x12 = if borrow then 18446744073709551615#64 else 0#64) :
    let out := runDecoded maskModulus s
    lowRegs out = lowRegs s ∧ highRegs out = (if borrow then highRegs s else zeroWords) ∧
      out.status = s.status ∧ out.mem = s.mem ∧ out.sp = s.sp := by
  cases borrow <;> simp (config := {decide := true}) [maskModulus, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, lowRegs, highRegs, zeroWords, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, mask, full_mask]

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
    trace_read_write_reg64, lowRegs, highRegs, addLimbs, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, add_value, add_carry]

end Crypto.P256.ModSub.ARM64

namespace Crypto.P256.ModSub.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (Access ReadBlock WriteBlock armInputs armModulus armFinish load_inputs load_modulus
  finish_effect writeLimbs readLimbs lowRegs highRegs options)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (addWord addWord_value)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

private theorem add_zero_word (w : Word) : addWord w 0#64 false = (w, false) := by
  have effect := addWord_value w 0#64 false
  have inputFits := w.isLt
  have outputFits := (addWord w 0#64 false).1.isLt
  simp only [BitVec.toNat_zero, Bool.toNat_false, Nat.add_zero] at effect
  have noCarry : (addWord w 0#64 false).2 = false := by
    cases flag : (addWord w 0#64 false).2 with
    | false => rfl
    | true =>
      simp only [flag, Bool.toNat_true, Nat.mul_one, Crypto.Poly1305.radix, Nat.reducePow] at effect
      omega
  rw [noCarry, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at effect
  exact Prod.ext (BitVec.eq_of_toNat_eq effect) noCarry

private theorem add_zero_words (w : Words) : (addLimbs w zeroWords).1 = w := by
  cases w
  simp [addLimbs, zeroWords, add_zero_word]

def body : List Arm64.Instr := armInputs ++ differences ++ armModulus ++ maskModulus ++ corrections

def execute (s : Arm64.State) := runDecoded code s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem serial_effect (s : Arm64.State) (perm : Access s) :
    let out := execute s
    out.mem = writeLimbs s.mem (s.readReg64 .x0) (subtractResidues
      (readLimbs s.mem (s.readReg64 .x1)) (readLimbs s.mem (s.readReg64 .x2))
      (readLimbs s.mem (s.readReg64 .x3))) ∧
    out.status = s.status ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp := by
  let left := readLimbs s.mem (s.readReg64 .x1)
  let right := readLimbs s.mem (s.readReg64 .x2)
  let modulus := readLimbs s.mem (s.readReg64 .x3)
  let diff := subLimbs left right
  let inputs := runDecoded armInputs s
  let reduced := runDecoded differences inputs
  let fetched := runDecoded armModulus reduced
  let masked := runDecoded maskModulus fetched
  let corrected := runDecoded corrections masked
  obtain ⟨a, b, initialMemory, initialStatus, initialStack⟩ := load_inputs s perm.left perm.right
  obtain ⟨difference, maskReg, subStatus, subMemory, subStack⟩ := subtract_registers inputs
  change lowRegs inputs = left at a
  change highRegs inputs = right at b
  rw [a, b] at difference maskReg
  have modulusArg : reduced.readReg64 .x3 = s.readReg64 .x3 := by
    have frame := decoded_register_frame options (armInputs ++ differences) s (by decide +kernel)
    have keeps := frame.regs 3#5 (by decide)
    rwa [run_append] at keeps
  have modPermission : ReadBlock reduced.mem (reduced.readReg64 .x3) := by
    rw [subMemory, initialMemory, modulusArg]
    exact perm.modulus
  obtain ⟨fetchedDiff, fetchedMod, fetchedMask, fetchMem, fetchStatus, fetchStack⟩ := load_modulus reduced modPermission
  rw [subMemory, initialMemory, modulusArg] at fetchedMod
  obtain ⟨maskedDiff, maskedMod, maskStatus, maskMem, maskStack⟩ := masked_modulus fetched diff.2 (fetchedMask.trans maskReg)
  obtain ⟨correctedResult, correctionStatus, correctionMem, correctionStack⟩ := correct_registers masked
  rw [maskedDiff, fetchedDiff, difference, maskedMod, fetchedMod] at correctedResult
  have finalResult : lowRegs corrected = subtractResidues left right modulus := by
    change lowRegs corrected = if diff.2 then (addLimbs diff.1 modulus).1 else diff.1
    rw [correctedResult]
    cases borrow : diff.2 <;> simp [borrow, add_zero_words] <;> rfl
  have correctedMemory : corrected.mem = s.mem := correctionMem.trans (maskMem.trans (fetchMem.trans (subMemory.trans initialMemory)))
  have outParams : corrected.readReg64 .x0 = s.readReg64 .x0 ∧ corrected.readReg64 .lr = s.readReg64 .lr := by
    have frame := decoded_register_frame options body s (by decide +kernel)
    have values := And.intro (frame.regs 0#5 (by decide)) (frame.regs 30#5 (by decide))
    simpa only [body, run_append, corrected, masked, fetched, reduced, inputs] using values
  have stores : WriteBlock corrected.mem (corrected.readReg64 .x0) := by
    rw [correctedMemory, outParams.1]
    exact perm.output
  obtain ⟨memory, active, pc, stack⟩ := finish_effect corrected stores
  rw [correctedMemory, outParams.1, finalResult] at memory
  have run : execute s = runDecoded armFinish corrected := by
    simp only [execute, code, run_append, corrected, masked, fetched, reduced, inputs]
  dsimp only
  rw [run]
  exact ⟨memory, active.trans (correctionStatus.trans (maskStatus.trans (fetchStatus.trans (subStatus.trans initialStatus)))),
    pc.trans outParams.2, stack.trans (correctionStack.trans (maskStack.trans (fetchStack.trans (subStack.trans initialStack))))⟩

end Crypto.P256.ModSub.ARM64
