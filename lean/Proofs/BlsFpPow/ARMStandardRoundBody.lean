import Proofs.BlsFpPow.ARMStandardComputeDigit
import Proofs.BlsFpPow.ARMStandardFourSquares

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem round_body {base : Word} (c : Invocation base) {s : State} (i : Fin 96)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 280#64)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (table : ∀ j : Fin 16, 0 < j.val →
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      (readWords out.mem (slot c.cpu 0).base).value = powerValue a (n * 16 + digit c.exponentWords.value i.val) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = base + 428#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 := by
  obtain ⟨mid, early, squares, value, other, ret, stack, active, working, wcode, pcode,
    r19, r20, r21, _, _⟩ := four_squares c work live pc wrapper product a n acc
  have midPC : mid.pc = base + 344#64 := by rw [ret, pc]; bv_omega
  have midTable : ∀ j : Fin 16, 0 < j.val →
      (readWords mid.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
    intro j positive
    have bound : 2 ≤ (tableSlot j).val := by change 2 ≤ j.val + 1; omega
    rw [other (tableSlot j) bound]
    exact table j positive
  obtain ⟨out, later, path, result, kept, outPC, outStack, running, finalWork, finalWrapper, finalProduct,
    q19, q20, q21⟩ := compute_digit c i working active midPC (r21.trans index) (r20.trans address)
      wcode pcode a (n * 16) value midTable
  refine ⟨out, early ++ later, squares.append path, result, ?_, outPC, outStack.trans stack, running,
    finalWork, finalWrapper, finalProduct, q19.trans r19, q20.trans r20, q21.trans r21⟩
  intro j bound
  exact (kept j bound).trans (other j bound)

end Crypto.BlsFpPow.ARM64.Standard
