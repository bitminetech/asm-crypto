import Proofs.BlsFpPow.ARMStandardScan
import Proofs.BlsFpPow.ARMStandardFirstLatch

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (EncodedExponent ScanResult)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem initialize_nonzero {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 152#64)
    (index : s.readReg64 .x21 = 95#64)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (table : ∀ j : Fin 16,
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (nonzero : rounds c.exponentWords.value 96 ≠ 0) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      RoundEntry c out a (rounds c.exponentWords.value 96 - 1)
        (digit c.exponentWords.value (rounds c.exponentWords.value 96 - 1)) := by
  let e := c.exponentWords.value
  let below := rounds e 96 - 1
  have fits : below < 96 := by have h := rounds_le e 96; unfold below; omega
  let digitIndex : Fin 96 := ⟨below, fits⟩
  let selected : Fin 16 := ⟨digit e below, digit_bound _ _⟩
  have encoded := exponent_available c work address
  obtain ⟨scanned, first, scanPath, scan⟩ := scan_leading base s e 95 (by decide) pc live wrapper index encoded
  have scanPC : scanned.pc = base + 224#64 := by simpa [e, nonzero] using scan.pc
  have choice : scanned.readReg64 .x22 = BitVec.ofNat 64 selected.val := scan.digit nonzero
  have cursor : scanned.readReg64 .x21 = BitVec.ofNat 64 digitIndex.val := scan.index nonzero
  have scanWork : WorkingMemory c scanned := by
    refine ⟨scan.stack.trans work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [scan.memory]; exact work.sameOutsideStack p outside
    · intro p len read; rw [scan.memory]; exact work.readable p len read
    · intro p len; rw [scan.memory]; exact work.writable p len
    · intro p saved; rw [scan.memory]; exact work.saved p saved
  have scanLive : scanned.status = .Running := scan.status.trans live
  obtain ⟨copied, middle, copyPath, value, other, copyPC, copyStack, copyLive, copyWork, copyWrapper, copyProduct,
    r19, r20, r21, _, _⟩ := top_copy c selected choice scanWork scanLive scanPC
      (scanPath.keeps_code wrapper) (scanPath.keeps_code product)
  have atLatch : copied.pc = base + 272#64 := by rw [copyPC, scanPC]; bv_omega
  have copyValue : (readWords copied.mem (slot c.cpu 0).base).value = powerValue a selected.val := by
    rw [value, scan.memory]; exact table selected
  have copyTable : ∀ j : Fin 16, 0 < j.val →
      (readWords copied.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
    intro j positive
    rw [other (tableSlot j) (slot_separated c (by change 0 < j.val + 1; omega)), scan.memory]
    exact table j
  obtain ⟨out, last, latch, entry⟩ := first_latched c a selected.val digitIndex copyWork copyLive atLatch
    (r21.trans cursor) (r19.trans (scan.destination.trans destination)) (r20.trans (scan.exponent.trans address))
    copyValue copyTable copyWrapper
  exact ⟨out, first ++ middle ++ last, (scanPath.append copyPath).append latch, entry⟩

end Crypto.BlsFpPow.ARM64.Standard
