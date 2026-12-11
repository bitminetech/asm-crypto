import Proofs.KzgFrSub.ARMEffects
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Kzg.FrSub.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (addWord addWord_value)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def constantAddr (s : Arm64.State) : Word :=
  s.pc + BitVec.ofNat 64 arm64ModulusOffset

structure Operands (s : Arm64.State) : Prop where
  left : ReadBlock s.mem (s.readReg64 .x0)
  right : ReadBlock s.mem (s.readReg64 .x1)
  pool : ReadBlock s.mem (constantAddr s)
  poolValue : readLimbs s.mem (constantAddr s) = modulusWords
  output : WriteBlock s.mem (s.readReg64 .x2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem loaded_pc (s : Arm64.State) (a : ReadBlock s.mem (s.readReg64 .x0))
    (b : ReadBlock s.mem (s.readReg64 .x1)) :
    (runDecoded armInputs s).pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [armInputs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, BitVec.add_assoc,
    a.first, a.second, a.third, a.fourth, b.first, b.second, b.third, b.fourth]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem reduced_pc (s : Arm64.State) :
    (runDecoded differences s).pc = s.pc + 20#64 := by
  simp [differences, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.State.writeReg, BitVec.add_assoc]

private theorem located (s : Arm64.State) :
    let out := runDecoded locateModulus s
    out.readReg64 .x12 = s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 36) ∧
      lowRegs out = lowRegs s ∧ out.readReg64 .x11 = s.readReg64 .x11 ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [locateModulus, runDecoded, Arm64.execInstWithSvc,
    lowRegs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x11, Arm64.Reg.x12]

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

def body : List Arm64.Instr := armInputs ++ differences ++ locateModulus ++ armModulus ++ maskModulus ++ corrections

def execute (s : Arm64.State) := runDecoded code s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem serial_effect (s : Arm64.State) (perm : Operands s) :
    let out := execute s
    out.mem = writeLimbs s.mem (s.readReg64 .x2) (subtractResidues
      (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
      modulusWords) ∧
    out.status = s.status ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0 := by
  let left := readLimbs s.mem (s.readReg64 .x0)
  let right := readLimbs s.mem (s.readReg64 .x1)
  let modulus := modulusWords
  let diff := subLimbs left right
  let inputs := runDecoded armInputs s
  let reduced := runDecoded differences inputs
  let addressed := runDecoded locateModulus reduced
  let fetched := runDecoded armModulus addressed
  let masked := runDecoded maskModulus fetched
  let corrected := runDecoded corrections masked
  obtain ⟨a, b, initialMemory, initialStatus, initialStack⟩ := load_inputs s perm.left perm.right
  obtain ⟨difference, maskReg, subStatus, subMemory, subStack⟩ := subtract_registers inputs
  change lowRegs inputs = left at a
  change highRegs inputs = right at b
  rw [a, b] at difference maskReg
  obtain ⟨location, keptDiff, keptMask, locateMem, locateStatus, locateStack⟩ := located reduced
  have poolAddress : addressed.readReg64 .x12 = constantAddr s := by
    rw [location, reduced_pc, loaded_pc s perm.left perm.right]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have addressedMemory : addressed.mem = s.mem := locateMem.trans (subMemory.trans initialMemory)
  have modPermission : ReadBlock addressed.mem (addressed.readReg64 .x12) := by
    rw [addressedMemory, poolAddress]
    exact perm.pool
  obtain ⟨fetchedDiff, fetchedMod, fetchedMask, fetchMem, fetchStatus, fetchStack⟩ :=
    load_modulus addressed modPermission
  rw [addressedMemory, poolAddress, perm.poolValue] at fetchedMod
  obtain ⟨maskedDiff, maskedMod, maskStatus, maskMem, maskStack⟩ := masked_modulus fetched diff.2 (fetchedMask.trans (keptMask.trans maskReg))
  obtain ⟨correctedResult, correctionStatus, correctionMem, correctionStack⟩ := correct_registers masked
  rw [maskedDiff, fetchedDiff, keptDiff, difference, maskedMod, fetchedMod] at correctedResult
  have finalResult : lowRegs corrected = subtractResidues left right modulus := by
    change lowRegs corrected = if diff.2 then (addLimbs diff.1 modulus).1 else diff.1
    rw [correctedResult]
    cases borrow : diff.2 <;> simp [borrow, add_zero_words] <;> rfl
  have correctedMemory : corrected.mem = s.mem := correctionMem.trans (maskMem.trans (fetchMem.trans addressedMemory))
  have outParams : corrected.readReg64 .x2 = s.readReg64 .x2 ∧ corrected.readReg64 .lr = s.readReg64 .lr := by
    let keep : Nat → Bool := fun r => r == 2 || r == 30
    have frame := decoded_register_frame keep body s (by decide +kernel)
    have values := And.intro (frame.regs 2#5 (by decide)) (frame.regs 30#5 (by decide))
    simpa only [body, run_append, corrected, masked, fetched, addressed, reduced, inputs] using values
  have stores : WriteBlock corrected.mem (corrected.readReg64 .x2) := by
    rw [correctedMemory, outParams.1]
    exact perm.output
  obtain ⟨memory, active, pc, stack, zero⟩ := finish_effect corrected stores
  rw [correctedMemory, outParams.1, finalResult] at memory
  have run : execute s = runDecoded armFinish corrected := by
    simp only [execute, code, run_append, corrected, masked, fetched, addressed, reduced, inputs]
  dsimp only
  rw [run]
  exact ⟨memory, active.trans (correctionStatus.trans (maskStatus.trans (fetchStatus.trans (locateStatus.trans (subStatus.trans initialStatus))))),
    pc.trans outParams.2, stack.trans (correctionStack.trans (maskStack.trans (fetchStack.trans (locateStack.trans (subStack.trans initialStack))))), zero⟩

end Crypto.Kzg.FrSub.ARM64
