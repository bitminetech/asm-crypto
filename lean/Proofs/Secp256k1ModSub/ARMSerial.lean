import Proofs.ModularSub.ARMEffects
import Proofs.Ed25519ScalarAdd.ARMSerial
import Proofs.Secp256k1ModSub.ARMReplay

namespace Crypto.Secp256k1.ModSub.ARM64
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (lowRegs highRegs)
private def zeroWords : Words := ⟨0, 0, 0, 0⟩
open Crypto.P256.ModSub.ARM64 (differences maskModulus corrections subtract_registers masked_modulus correct_registers)
open Crypto.Ed25519.ScalarAdd.ARM64 (Access options ReadBlock WriteBlock armInputs armModulus armFinish
  load_inputs load_modulus finish_effect writeLimbs readLimbs)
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

def execute (s : Arm64.State) := runDecoded code s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem serial_effect (s : Arm64.State) (perm : Access s) :
    let out := execute s
    out.mem = writeLimbs s.mem (s.readReg64 .x3) (subtractResidues
      (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
      (readLimbs s.mem (s.readReg64 .x2))) ∧
    out.status = s.status ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0 := by
  let left := readLimbs s.mem (s.readReg64 .x0)
  let right := readLimbs s.mem (s.readReg64 .x1)
  let modulus := readLimbs s.mem (s.readReg64 .x2)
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
  have modulusArg : reduced.readReg64 .x2 = s.readReg64 .x2 := by
    have frame := decoded_register_frame options (armInputs ++ differences) s (by decide +kernel)
    have keeps := frame.regs 2#5 (by decide)
    rwa [run_append] at keeps
  have modPermission : ReadBlock reduced.mem (reduced.readReg64 .x2) := by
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
    cases borrow : diff.2 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact add_zero_words _
    · rfl
  have correctedMemory : corrected.mem = s.mem := correctionMem.trans (maskMem.trans (fetchMem.trans (subMemory.trans initialMemory)))
  have outParams : corrected.readReg64 .x3 = s.readReg64 .x3 ∧ corrected.readReg64 .lr = s.readReg64 .lr := by
    have frame := decoded_register_frame options body s (by decide +kernel)
    have values := And.intro (frame.regs 3#5 (by decide)) (frame.regs 30#5 (by decide))
    simpa only [body, run_append, corrected, masked, fetched, reduced, inputs] using values
  have stores : WriteBlock corrected.mem (corrected.readReg64 .x3) := by
    rw [correctedMemory, outParams.1]
    exact perm.output
  obtain ⟨memory, active, pc, stack, zero⟩ := finish_effect corrected stores
  rw [correctedMemory, outParams.1, finalResult] at memory
  have run : execute s = runDecoded armFinish corrected := by
    simp only [execute, code, body, run_append, corrected, masked, fetched, reduced, inputs]
  dsimp only
  rw [run]
  exact ⟨memory, active.trans (correctionStatus.trans (maskStatus.trans (fetchStatus.trans (subStatus.trans initialStatus)))),
    pc.trans outParams.2, stack.trans (correctionStack.trans (maskStack.trans (fetchStack.trans (subStack.trans initialStack)))), zero⟩

end Crypto.Secp256k1.ModSub.ARM64
