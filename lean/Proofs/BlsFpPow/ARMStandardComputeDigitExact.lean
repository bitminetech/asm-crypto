import Proofs.BlsFpPow.ARMStandardDigitPath
import Proofs.BlsFpPow.ARMStandardExponent
import Proofs.BlsFpPow.ARMStandardDigitUpdateExact
import Proofs.BlsFpPow.ARMStandardComputeDigit

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (inspect Inspected EncodedExponent)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Cryptography.Bls (Fp)

def digitComputeResult {base : Word} (c : Invocation base) (s : State) (i : Fin 96) : State :=
  let branch := execute DigitSite.round.test (runDecoded inspect s)
  if digit c.exponentWords.value i.val = 0 then branch else scratchResult (digitResult branch)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem compute_digit_exact {base : Word} (c : Invocation base) {s : State} (i : Fin 96)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 344#64)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (table : ∀ j : Fin 16, 0 < j.val →
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val) :
    ∃ events, LinkedExecution (imageAt base) s events (digitComputeResult c s i) ∧
      (readWords (digitComputeResult c s i).mem (slot c.cpu 0).base).value = powerValue a (n + digit c.exponentWords.value i.val) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords (digitComputeResult c s i).mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      (digitComputeResult c s i).pc = base + 428#64 ∧ (digitComputeResult c s i).sp = s.sp ∧ (digitComputeResult c s i).status = .Running ∧ WorkingMemory c (digitComputeResult c s i) ∧
      (imageAt base .wrapper).CodeLoaded (digitComputeResult c s i).mem ∧ (imageAt base .product).CodeLoaded (digitComputeResult c s i).mem ∧
      (digitComputeResult c s i).readReg64 .x19 = s.readReg64 .x19 ∧ (digitComputeResult c s i).readReg64 .x20 = s.readReg64 .x20 ∧
      (digitComputeResult c s i).readReg64 .x21 = s.readReg64 .x21 := by
  let d := digit c.exponentWords.value i.val
  let inspected := runDecoded inspect s
  let branch := execute DigitSite.round.test inspected
  have encoded := exponent_available c work address
  have input := encoded.atDigit i
  obtain ⟨early, checked, effect, jump, memory, stack, active⟩ :=
    DigitSite.round.path c.exponentWords.value i pc wrapper live index input.1 input.2
  change LinkedExecution (imageAt base) s early branch at checked
  change Inspected s inspected d at effect
  change branch.pc = base + BitVec.ofNat 64 (DigitSite.round.next d) at jump
  have r19 : branch.readReg64 .x19 = s.readReg64 .x19 := (digit_test_reg inspected .x19).trans effect.result
  have r20 : branch.readReg64 .x20 = s.readReg64 .x20 := (digit_test_reg inspected .x20).trans effect.address
  have r21 : branch.readReg64 .x21 = s.readReg64 .x21 := (digit_test_reg inspected .x21).trans effect.index
  have working : WorkingMemory c branch := by
    refine ⟨stack.trans work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [memory]; exact work.sameOutsideStack p outside
    · intro p len read; rw [memory]; exact work.readable p len read
    · intro p len; rw [memory]; exact work.writable p len
    · intro p saved; rw [memory]; exact work.saved p saved
  by_cases zero : d = 0
  · have result : digitComputeResult c s i = branch := if_pos zero
    rw [result]
    refine ⟨early, checked, ?_, ?_, ?_, stack, active.trans live, working,
      checked.keeps_code wrapper, checked.keeps_code product, r19, r20, r21⟩
    · change (readWords branch.mem (slot c.cpu 0).base).value = powerValue a (n + d)
      rw [memory, zero, Nat.add_zero]; exact acc
    · intro j _; rw [memory]
    · simpa only [DigitSite.next, zero, if_true] using jump
  · let chosen : Fin 16 := ⟨d, digit_bound _ _⟩
    have pos : 0 < chosen.val := Nat.pos_of_ne_zero zero
    have atProduct : branch.pc = base + 368#64 := by simpa only [DigitSite.next, zero, if_false] using jump
    have observed : branch.readReg64 .x22 = BitVec.ofNat 64 chosen.val :=
      (digit_test_reg inspected .x22).trans effect.value
    let out := scratchResult (digitResult branch)
    obtain ⟨later, path, value, other, ret, sp, running, kept, wcode, pcode, q19, q20, q21, _, _⟩ :=
      digit_update_exact c chosen pos working (active.trans live) atProduct observed
        (checked.keeps_code wrapper) (checked.keeps_code product) a n (by rw [memory]; exact acc)
        (by rw [memory]; exact table chosen pos)
    have result : digitComputeResult c s i = out := if_neg zero
    rw [result]
    refine ⟨early ++ later, checked.append path, value, ?_, ?_, sp.trans stack, running, kept,
      wcode, pcode, q19.trans r19, q20.trans r20, q21.trans r21⟩
    · intro j bound; rw [other j bound, memory]
    · rw [ret, atProduct]; bv_omega

end Crypto.BlsFpPow.ARM64.Standard
