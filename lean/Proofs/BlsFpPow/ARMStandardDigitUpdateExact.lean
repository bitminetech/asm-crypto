import Proofs.BlsFpPow.ARMStandardCopyExact
import Proofs.BlsFpPow.ARMStandardDigitProductExact

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem digit_update_exact {base : Word} (c : Invocation base) {s : State} (digit : Fin 16)
    (nonzero : 0 < digit.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 368#64)
    (index : s.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (selected : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val) :
    ∃ events,
      LinkedExecution (imageAt base) s events (scratchResult (digitResult s)) ∧
      (readWords (scratchResult (digitResult s)).mem (slot c.cpu 0).base).value = powerValue a (n + digit.val) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords (scratchResult (digitResult s)).mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      (scratchResult (digitResult s)).pc = s.pc + 60#64 ∧ (scratchResult (digitResult s)).sp = s.sp ∧ (scratchResult (digitResult s)).status = .Running ∧ WorkingMemory c (scratchResult (digitResult s)) ∧
      (imageAt base .wrapper).CodeLoaded (scratchResult (digitResult s)).mem ∧ (imageAt base .product).CodeLoaded (scratchResult (digitResult s)).mem ∧
      (scratchResult (digitResult s)).readReg64 .x19 = s.readReg64 .x19 ∧ (scratchResult (digitResult s)).readReg64 .x20 = s.readReg64 .x20 ∧
      (scratchResult (digitResult s)).readReg64 .x21 = s.readReg64 .x21 ∧ (scratchResult (digitResult s)).readReg64 .x22 = s.readReg64 .x22 ∧
      (scratchResult (digitResult s)).readReg64 .x23 = s.readReg64 .x23 := by
  let mid := digitResult s
  obtain ⟨early, path, value, other, ret, stack, active, working, wcode, pcode,
    r19, r20, r21, r22, r23⟩ := digit_product_exact c digit nonzero work live pc index wrapper product a n acc selected
  have midPC : mid.pc = base + 396#64 := by rw [ret, pc]; bv_omega
  let out := scratchResult mid
  obtain ⟨later, cp, copied, otherCopy, cpPC, cpStack, cpLive, cpWork, cpWrapper, cpProduct,
    c19, c20, c21, c22, c23⟩ := scratch_copy_exact c working active midPC wcode pcode
  refine ⟨early ++ later, path.append cp, ?_, ?_, ?_, cpStack.trans stack, cpLive, cpWork,
    cpWrapper, cpProduct, c19.trans r19, c20.trans r20, c21.trans r21, c22.trans r22, c23.trans r23⟩
  · rw [copied]
    exact value
  · intro j bound
    have d0 : (slot c.cpu 0).Disjoint (slot c.cpu j) := slot_separated c (by change 0 < j.val; omega)
    have d1 : (slot c.cpu 1).Disjoint (slot c.cpu j) := slot_separated c (by change 1 < j.val; omega)
    exact (otherCopy j d0).trans (other j d1)
  · rw [cpPC, ret]; bv_omega

end Crypto.BlsFpPow.ARM64.Standard
