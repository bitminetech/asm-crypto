import Proofs.BlsFpPow.ARMStandardCopy

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem digit_update {base : Word} (c : Invocation base) {s : State} (digit : Fin 16)
    (nonzero : 0 < digit.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 368#64)
    (index : s.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (selected : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val) :
    ∃ out events,
      LinkedExecution (imageAt base) s events out ∧
      (readWords out.mem (slot c.cpu 0).base).value = powerValue a (n + digit.val) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 60#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
  obtain ⟨mid, early, path, value, other, ret, stack, active, working, wcode, pcode,
    r19, r20, r21, r22, r23⟩ := digit_product c digit nonzero work live pc index wrapper product a n acc selected
  have midPC : mid.pc = base + 396#64 := by rw [ret, pc]; bv_omega
  obtain ⟨out, later, cp, copied, otherCopy, cpPC, cpStack, cpLive, cpWork, cpWrapper, cpProduct,
    c19, c20, c21, c22, c23⟩ := scratch_copy c working active midPC wcode pcode
  refine ⟨out, early ++ later, path.append cp, ?_, ?_, ?_, cpStack.trans stack, cpLive, cpWork,
    cpWrapper, cpProduct, c19.trans r19, c20.trans r20, c21.trans r21, c22.trans r22, c23.trans r23⟩
  · rw [copied]
    exact value
  · intro j bound
    have d0 : (slot c.cpu 0).Disjoint (slot c.cpu j) := slot_separated c (by change 0 < j.val; omega)
    have d1 : (slot c.cpu 1).Disjoint (slot c.cpu j) := slot_separated c (by change 1 < j.val; omega)
    exact (otherCopy j d0).trans (other j d1)
  · rw [cpPC, ret]; bv_omega

end Crypto.BlsFpPow.ARM64.Standard
