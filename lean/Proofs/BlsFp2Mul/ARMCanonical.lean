import Proofs.BlsFp2Mul.ARMWideCode
import Proofs.BlsFp2Mul.ARMProductRows
import Proofs.BlsFp2Mul.ARMRedc
import Proofs.BlsFp2Mul.WideSubtract
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.ARMFlags

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.ARM64 (sbcs)
open Crypto.Curve25519Sub (subWord)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (TableReads pstate_write pstate_after_advance pstate_after_set)

theorem sub_result (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).1 = (subWord a b (!noBorrow)).1 := by
  simpa only [Bool.not_not, Crypto.BlsFpSub.subWord_agrees] using
    (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!noBorrow)).1

theorem sub_carry (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).2.c = !(subWord a b (!noBorrow)).2 := by
  simpa only [Bool.not_not, Crypto.BlsFpSub.subWord_agrees] using
    (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!noBorrow)).2

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem subtract_reduced (s : Arm64.State) (readable : TableReads s.mem (s.readReg64 .x27)) :
    let out := runDecoded subtractModulus s
    let diff := subtractWords (wideWords s 6) (tableWords s) false
    multiplicand out = diff.1 ∧ wideWords out 6 = wideWords s 6 ∧
      out.pstate.c = !diff.2 ∧ Stable s out := by
  have h0 := readable.first
  have h1 := readable.second
  have h2 := readable.third
  have h3 := readable.fourth
  have h4 := readable.fifth
  have h5 := readable.sixth
  simp only [Arm64.Reg.x27] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [subtractModulus, subtractWords, ldp, subs, sbcs, indices, lane,
      wideWords, wideRegisters, multiplicand, multiplicandRegister, multiplicandRegisters, tableWords, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.execAddSubCarry,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
      sub_result, sub_carry, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, Arm64.Reg.x0, Arm64.Reg.x3,
      Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x15,
      Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x27, Arm64.Reg.lr]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem select_reduced (s : Arm64.State) :
    let out := runDecoded selectReduced s
    wideWords out 6 = (if s.pstate.c then multiplicand s else wideWords s 6) ∧ Stable s out := by
  cases c : s.pstate.c <;>
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [selectReduced, indices, lane, wideRegisters, wideWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, Arm64.execInstWithSvc,
      Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, c, Arm64.Reg.x0, Arm64.Reg.x3,
      Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16,
      Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x27, Arm64.Reg.lr]

attribute [local irreducible] runDecoded

theorem canonicalize (s : Arm64.State) (table : Constants s)
    (bound : pack (wideWords s 6) < 2 * modulus) :
    let out := runDecoded (subtractModulus ++ selectReduced) s
    pack (wideWords out 6) = pack (wideWords s 6) % modulus ∧ Stable s out := by
  let temp := runDecoded subtractModulus s
  obtain ⟨diff, old, carry, stable⟩ := subtract_reduced s table.readable
  obtain ⟨result, last⟩ := select_reduced temp
  have size : (wideWords s 6).length = (tableWords s).length := rfl
  have flag := subtractWords_borrow (wideWords s 6) (tableWords s) size
  rw [table.modulusValue] at flag
  change pack (wideWords (runDecoded (subtractModulus ++ selectReduced) s) 6) = _ ∧ _
  rw [run_append, result, carry, flag]
  refine ⟨?_, stable.trans last⟩
  have oldWords : wideWords temp 6 = wideWords s 6 := old
  have diffWords : multiplicand temp = (subtractWords (wideWords s 6) (tableWords s) false).1 := diff
  by_cases less : pack (wideWords s 6) < modulus
  · simp [less, oldWords, Nat.mod_eq_of_lt less]
  · have enough : pack (tableWords s) ≤ pack (wideWords s 6) := by
      rw [table.modulusValue]
      omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt less), Nat.mod_eq_of_lt (by omega)]
    simp [less, diffWords, subtractWords_no_borrow _ _ size enough, table.modulusValue]

theorem reduction_canonical (s : Arm64.State) (table : Constants s)
    (bound : pack (wideWords s 0) < 2 * modulus * modulus) :
    let out := runDecoded (redcCode ++ (subtractModulus ++ selectReduced)) s
    pack (wideWords out 6) = finishWide (pack (wideWords s 0)) ∧ Stable s out := by
  let temp := runDecoded redcCode s
  obtain ⟨value, stable⟩ := reduction_value s table bound
  have tempBound : pack (wideWords temp 6) < 2 * modulus := by
    rw [value]
    exact redc_bound _ bound
  obtain ⟨answer, last⟩ := canonicalize temp (stable.constants table) tempBound
  change pack (wideWords (runDecoded (redcCode ++ (subtractModulus ++ selectReduced)) s) 6) = _ ∧ _
  rw [run_append, answer, value]
  refine ⟨?_, stable.trans last⟩
  have done := finish_wide (pack (wideWords s 0)) bound
  rw [done, redc_scaled]

end Crypto.BlsFp2Mul.ARM64
