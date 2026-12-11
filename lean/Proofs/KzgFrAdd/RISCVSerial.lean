import Proofs.KzgFrAdd.RISCVEffects
import Proofs.KzgFrAdd.Limbs
import Proofs.ModularAdd.RISCVAccess
import Proofs.RISCV64.Generated.SailKzgFrAddDecode

namespace Crypto.Kzg.FrAdd.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (execute readLimbs flagWord sub_lo single_borrow writeLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.AES128CTR.RISCV64 (Op)

private theorem sub_zero_limbs (w : Words) : (subLimbs w zeroWords).1 = w := by
  cases w
  simp [subLimbs, zeroWords, sub_zero_word]

def correction : List Op := measureBorrow ++ selectMask ++ subtractMasked

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem select_expression (a b m : Words) :
    selectLimbs a b m =
      let sum := addLimbs a b
      let reduced := subLimbs sum.1 m
      if sum.2.toNat < reduced.2.toNat then sum.1 else reduced.1 := rfl

attribute [local irreducible] sumCode locate measureBorrow selectMask subtractMasked stores selectLimbs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem correction_effect (s : CPU) (carry : Bool) (carryReg : s.reg 7#5 = flagWord carry) :
    let difference := subLimbs (accumulated s) (readLimbs s.mem (s.reg 10#5))
    let out := execute correction s
    accumulated out = (if carry.toNat < difference.2.toNat then accumulated s else difference.1) ∧
      out.mem = s.mem ∧ out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  let difference := subLimbs (accumulated s) (readLimbs s.mem (s.reg 10#5))
  let measured := execute measureBorrow s
  let masked := execute selectMask measured
  obtain ⟨measuredSum, borrow, measuredMem, measuredCarry, measuredPool, measuredDst, measuredLink, measuredStack⟩ :=
    borrow_effect s
  obtain ⟨maskedSum, mask, clear, maskedPool, maskedMem, maskedDst, maskedLink, maskedStack⟩ :=
    mask_effect measured carry difference.2 (measuredCarry.trans carryReg) borrow
  obtain ⟨reduced, reducedMem, reducedDst, reducedLink, reducedStack⟩ := reduce_effect masked (carry || !difference.2) mask clear
  rw [maskedSum, measuredSum, maskedMem, measuredMem, maskedPool, measuredPool] at reduced
  have result : accumulated (execute subtractMasked masked) =
      (if carry.toNat < difference.2.toNat then accumulated s else difference.1) := by
    cases carry <;> cases hb : difference.2 <;>
      simp only [Bool.false_or, Bool.true_or, hb, Bool.not_true, Bool.not_false, Bool.toNat_false, Bool.toNat_true,
        Bool.false_eq_true, if_false, if_true, Nat.reduceLT, sub_zero_limbs] at reduced ⊢ <;>
      exact reduced
  simpa only [correction, execute_append, measured, masked] using
    And.intro result ⟨reducedMem.trans (maskedMem.trans measuredMem),
      reducedDst.trans (maskedDst.trans measuredDst), reducedLink.trans (maskedLink.trans measuredLink),
      reducedStack.trans (maskedStack.trans measuredStack)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem serial_effect (s : CPU) (pool : readLimbs s.mem (constantAddr s.pc) = modulusWords) :
    let a := readLimbs s.mem (s.reg 10#5)
    let b := readLimbs s.mem (s.reg 11#5)
    let out := execute program s
    out.mem = writeLimbs s.mem (s.reg 12#5) (selectLimbs a b modulusWords) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 := by
  let a := readLimbs s.mem (s.reg 10#5)
  let b := readLimbs s.mem (s.reg 11#5)
  let sum := addLimbs a b
  let summed := execute sumCode s
  let addressed := execute locate summed
  let corrected := execute correction addressed
  obtain ⟨sumValue, carry, sumMem, sumPC, sumDst, sumLink, sumStack⟩ := sum_effect s
  obtain ⟨operands, address, heldCarry, addressMem, addressDst, addressLink, addressStack⟩ := locate_effect summed
  have poolAddr : addressed.reg 10#5 = constantAddr s.pc := by
    rw [address, sumPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  obtain ⟨selected, correctedMem, correctedDst, correctedLink, correctedStack⟩ :=
    correction_effect addressed sum.2 (heldCarry.trans carry)
  rw [operands, sumValue, addressMem, sumMem, poolAddr, pool] at selected
  have result : accumulated corrected = selectLimbs a b modulusWords :=
    selected.trans (select_expression a b modulusWords).symm
  obtain ⟨written, returned, stack, status⟩ := stores_effect corrected
  rw [correctedMem, addressMem, sumMem, correctedDst, addressDst, sumDst, result] at written
  have finalStack := stack.trans (correctedStack.trans (addressStack.trans sumStack))
  have finalLink : (execute stores corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 := by
    rw [returned, correctedLink, addressLink, sumLink]
  have execution : execute program s = execute stores corrected := by
    simp only [program, correction, execute_append, corrected, addressed, summed]
  dsimp only
  rw [execution]
  exact ⟨written, finalLink, finalStack, status⟩

end Crypto.Kzg.FrAdd.RISCV64
