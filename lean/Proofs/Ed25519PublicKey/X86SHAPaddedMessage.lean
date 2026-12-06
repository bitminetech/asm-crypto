import Proofs.Ed25519PublicKey.X86CallerSHACompressor
import Proofs.SHA512Block.SeedPadding

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block (paddedSeed)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.X86_64 (byteView_read byteView_read64 read64_write64)

private theorem offsetDifference (base a b : Val) :
    base + a - (base + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a = a + base := BitVec.add_comm _ _
    _ = ((a - b) + b) + base := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private def prefixBeforeLength (seed : Vector UInt8 32) (i : Nat) : BitVec 8 :=
  if i < 32 then seed[i]!.toBitVec else if i = 32 then 128#8 else 0#8

set_option maxRecDepth 8192 in
theorem finalPadded_prefix {base auth s seed} (entry : CallerSHAZeroPad base auth s seed) (i : Fin 128) :
    (finalPadded s).mem.read ((finalPadded s).regs.get .r12 + BitVec.ofNat 64 i.val) =
      prefixBeforeLength seed i.val := by
  let marked := finalMarked s
  let saved := finalSaved s
  let ptr := marked.regs.get .r12
  let p := ptr + BitVec.ofNat 64 i.val
  have same : (finalPadded s).regs.get .r12 = ptr :=
    zeroFinished_keepsReg marked entry.zeroes.input .r12 (by decide)
  rw [same]
  have final := zeroFinished_effect marked entry.zeroes.input
  by_cases low : i.val < 33
  · have here : (p - ptr).toNat < 33 := by
      rw [show p = _ from rfl, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      exact low
    have unchanged := final.2.2 p (.inl here)
    by_cases data : i.val < 32
    · have source : p = saved.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val := by
        change marked.regs.get .r12 + BitVec.ofNat 64 i.val = _
        rw [entry.view.buffer]
      have distinct : p ≠ saved.regs.get .rdi + 104#64 := by
        intro eq
        rw [source, BitVec.add_assoc, BitVec.add_right_inj] at eq
        exact (show ∀ j : Fin 32, 72#64 + BitVec.ofNat 64 j.val ≠ 104#64 by decide +kernel) ⟨i.val, data⟩ eq
      have bytes := entry.marker.seedBytes.copied ⟨i.val, data⟩
      have atMarker : marked.mem.read p = seed[i.val]!.toBitVec := by
        rw [entry.view.mem, Mem.read_write_ne _ _ _ _ distinct, source]
        have value : seed[i.val]! = seed[i.val]'data := getElem!_pos seed i.val data
        rw [value]
        exact bytes
      exact unchanged.trans (by simpa only [prefixBeforeLength, if_pos data] using atMarker)
    · have endSeed : i.val = 32 := by omega
      have marker : p = saved.regs.get .rdi + 104#64 := by
        change marked.regs.get .r12 + BitVec.ofNat 64 i.val = _
        rw [entry.view.buffer, endSeed, BitVec.add_assoc]
        rfl
      have markedByte : marked.mem.read p = 128#8 := by
        rw [entry.view.mem, marker, Mem.read_write_same]
      exact unchanged.trans (by simp only [prefixBeforeLength, if_neg data, if_pos endSeed, markedByte])
  · have zero := final.2.1 i.val (by omega) i.isLt
    simpa only [prefixBeforeLength, if_neg (by omega : ¬ i.val < 32), if_neg (by omega : i.val ≠ 32)] using zero

set_option maxRecDepth 8192 in
theorem finalLength_paddedSeed {base auth s seed} (entry : CallerSHAZeroPad base auth s seed) (i : Fin 128) :
    (finalLength s).mem.read ((finalLength s).regs.get .r12 + BitVec.ofNat 64 i.val) = (paddedSeed seed)[i.val].toBitVec := by
  let cleared := finalPadded s
  let skipped := finalSkipped s
  let wrote := finalLength s
  let ptr := cleared.regs.get .r12
  let p := ptr + BitVec.ofNat 64 i.val
  have cursor := seedSHAFinalPaddingExit entry
  have target : canonical (cleared.rip + 50#64) = true := by
    rw [show cleared.rip = _ from cursor.pc, BitVec.add_assoc]
    exact (cursor.code.code 109 (by decide +kernel)).1
  have guard := shaFinalBlockGuard_effect cleared cursor.live cursor.count target
  have ctx : skipped.regs.get .rbx = cleared.regs.get .rbx := by
    rw [show skipped.regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
  have buffer : skipped.regs.get .r12 = ptr := by
    rw [show skipped.regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12)]
  have count : skipped.mem.readSize .q (skipped.regs.get .rbx + 64#64) = 32#64 := by
    rw [show skipped.mem = _ from guard.memory, ctx]
    exact cursor.count
  have shape : wrote = finalLengthDone skipped := by
    unfold wrote finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have outBuffer : wrote.regs.get .r12 = ptr := by
    rw [shape, finalLength_keepsReg skipped guard.live count .r12 (by decide) (by decide), buffer]
  have memory : wrote.mem = (cleared.mem.writeSize .q (ptr + 112#64) 0#64).writeSize .q
      (ptr + 120#64) 0x0001000000000000#64 := by
    rw [shape, finalLength_memory skipped guard.live count, buffer, show skipped.mem = _ from guard.memory]
  rw [outBuffer]
  have prior : cleared.mem.read p = prefixBeforeLength seed i.val :=
    finalPadded_prefix entry i
  by_cases early : i.val < 112
  · have outside (n : Nat) (bound : n = 112 ∨ n = 120) :
        8 ≤ (p - (ptr + BitVec.ofNat 64 n)).toNat := by
      change 8 ≤ (ptr + BitVec.ofNat 64 i.val - (ptr + BitVec.ofNat 64 n)).toNat
      rw [offsetDifference]
      rcases bound with rfl | rfl
      · exact (show ∀ i : Fin 112, 8 ≤ (BitVec.ofNat 64 i.val - 112#64).toNat by decide +kernel) ⟨i.val, early⟩
      · exact (show ∀ i : Fin 112, 8 ≤ (BitVec.ofNat 64 i.val - 120#64).toNat by decide +kernel) ⟨i.val, early⟩
    change wrote.mem.read p = _
    rw [memory, store64_outside _ _ _ _ (outside 120 (.inr rfl)), store64_outside _ _ _ _ (outside 112 (.inl rfl)), prior]
    simp only [prefixBeforeLength, paddedSeed, Vector.getElem_ofFn, if_neg (by omega : i.val ≠ 126)]
    by_cases h : i.val < 32
    · simp only [h, if_true]
    · by_cases marker : i.val = 32 <;> simp only [h, marker, if_false, if_true] <;> rfl
  · have stored (addr : Val) (word : Val) (j : Fin 8) (read : wrote.mem.readSize .q addr = word) :
        wrote.mem.read (addr + BitVec.ofNat 64 j.val) = word.extractLsb' (8 * j.val) 8 := by
      have data := read64_byte (Crypto.X86_64.byteView wrote.mem) addr j
      rw [← byteView_read64, read, byteView_read] at data
      exact data.symm
    by_cases high : i.val < 120
    · let j : Fin 8 := ⟨i.val - 112, by omega⟩
      have addr : p = ptr + 112#64 + BitVec.ofNat 64 j.val := by
        change ptr + BitVec.ofNat 64 i.val = _
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add]
        congr 2
        change i.val = 112 + (i.val - 112)
        omega
      have read : wrote.mem.readSize .q (ptr + 112#64) = 0#64 := by
        rw [memory]
        suffices preserved : ((cleared.mem.writeSize .q (ptr + 112#64) 0#64).writeSize .q
            (ptr + 120#64) 0x0001000000000000#64).readSize .q (ptr + 112#64) =
              (cleared.mem.writeSize .q (ptr + 112#64) 0#64).readSize .q (ptr + 112#64) from
          preserved.trans (read64_write64 _ _ _)
        apply Mem.readN_congr
        intro k fit
        apply store64_outside
        rw [BitVec.add_assoc, offsetDifference]
        exact (show ∀ j : Fin 8, 8 ≤ (112#64 + BitVec.ofNat 64 j.val - 120#64).toNat by decide +kernel) ⟨k, fit⟩
      change wrote.mem.read p = _
      rw [addr, stored _ _ j read]
      simp only [paddedSeed, Vector.getElem_ofFn, if_neg (by omega : ¬ i.val < 32), if_neg (by omega : i.val ≠ 32),
        if_neg (by omega : i.val ≠ 126)]
      simp
    · let j : Fin 8 := ⟨i.val - 120, by have := i.isLt; omega⟩
      have addr : p = ptr + 120#64 + BitVec.ofNat 64 j.val := by
        change ptr + BitVec.ofNat 64 i.val = _
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 120 = 120#64 from rfl, ← BitVec.ofNat_add]
        congr 2
        change i.val = 120 + (i.val - 120)
        omega
      have read : wrote.mem.readSize .q (ptr + 120#64) = 0x0001000000000000#64 := by
        rw [memory, read64_write64]
      change wrote.mem.read p = _
      rw [addr, stored _ _ j read]
      simp only [paddedSeed, Vector.getElem_ofFn, if_neg (by omega : ¬ i.val < 32), if_neg (by omega : i.val ≠ 32)]
      have equiv : j.val = 6 ↔ i.val = 126 := by change i.val - 120 = 6 ↔ _; omega
      simp only [← equiv]
      exact (show ∀ j : Fin 8, (0x0001000000000000#64).extractLsb' (8 * j.val) 8 =
        (if j.val = 6 then (1 : UInt8) else 0).toBitVec by decide +kernel) j

end Crypto.Ed25519.PublicKey.X86_64
