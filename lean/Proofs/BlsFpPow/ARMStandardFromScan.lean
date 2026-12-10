import Proofs.BlsFpPow.ARMStandardNonzero
import Proofs.BlsFpPow.ARMStandardZeroCopy

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem from_scan {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 152#64)
    (index : s.readReg64 .x21 = 95#64)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (table : ∀ j : Fin 16,
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a 0 c.exponentWords.value := by
  by_cases nonzero : rounds c.exponentWords.value 96 ≠ 0
  · exact nonzero_from_scan c a work live pc index destination address table wrapper product nonzero
  · have zero : rounds c.exponentWords.value 96 = 0 := Classical.not_not.mp nonzero
    have encoded := exponent_available c work address
    obtain ⟨scanned, early, scanPath, scan⟩ := scan_leading base s c.exponentWords.value 95 (by decide) pc live wrapper index encoded
    have atZero : scanned.pc = base + 184#64 := by simpa [zero] using scan.pc
    have scanWork : WorkingMemory c scanned := by
      refine ⟨scan.stack.trans work.stack, ?_, ?_, ?_, ?_⟩
      · intro p outside; rw [scan.memory]; exact work.sameOutsideStack p outside
      · intro p len read; rw [scan.memory]; exact work.readable p len read
      · intro p len; rw [scan.memory]; exact work.writable p len
      · intro p saved; rw [scan.memory]; exact work.saved p saved
    have scanTable : ∀ j : Fin 16, 0 < j.val →
        (readWords scanned.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
      intro j _; rw [scan.memory]; exact table j
    obtain ⟨copied, middle, zeroPath, done⟩ := zero_copy_prefix c a scanWork (scan.status.trans live) atZero
      (scan.destination.trans destination) (scan.exponent.trans address) scanTable
      (scanPath.keeps_code wrapper) (scanPath.keeps_code product)
    obtain ⟨out, last, jump, result⟩ := finish_zero c a done ((scanPath.append zeroPath).keeps_code wrapper)
    have fits : c.exponentWords.value < 16 ^ 96 := exponent_value_fits c.exponentWords
    have exactZero := scanned_digits c.exponentWords.value fits
    rw [zero] at exactZero
    have valueZero : 0 = c.exponentWords.value := exactZero
    rw [← valueZero]
    exact ⟨out, (early ++ middle) ++ last, (scanPath.append zeroPath).append jump, result⟩

end Crypto.BlsFpPow.ARM64.Standard
