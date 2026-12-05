import Proofs.BlsFpFromBytes64.ARMFrame

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def preparedWord (s : State) (i : Nat) : Word :=
  if i < 8 then decodeWord s.mem ((input s).base + BitVec.ofNat 64 (56 - 8 * i)) else 0#64

def loadingMemory (s : State) (count : Nat) : Arm64.Memory :=
  writeWords (frameMem s 96#64) (low s).base (preparedWord s) count

theorem loading_keeps_outside {base : Word} (c : Invocation base) (count : Nat) (fits : count ≤ 12)
    (p : Word) (outside : ¬(stack c.cpu).Contains p) :
    (loadingMemory c.cpu count).cells p = c.cpu.mem.cells p := by
  let region := regionSlice (stack c.cpu) 32 (8 * count)
  have room : 32 + 8 * count ≤ (stack c.cpu).bytes := by
    change 32 + 8 * count ≤ 272
    omega
  have offFrame : 8 * 12 ≤ (p - (c.cpu.sp - 96#64)).toNat := by
    rw [← saved_address]
    exact caller_outside_delta _ (saved_valid c) _ (fun h => outside (saved_inside c _ h))
  have offLocal : 8 * count ≤ (p - (low c.cpu).base).toNat :=
    caller_outside_delta region (regionSlice_valid _ _ _ c.stackValid room) _
      (fun h => outside (regionSlice_inside _ _ _ c.stackValid room _ h))
  exact (writeWords_outside _ _ _ _ _ offLocal).trans (writeWords_outside _ _ _ 12 _ offFrame)

theorem loading_decode_word {base : Word} (c : Invocation base) (count offset : Nat)
    (extent : count ≤ 12) (fits : offset + 8 ≤ 64) :
    decodeWord (loadingMemory c.cpu count) ((input c.cpu).base + BitVec.ofNat 64 offset) =
      decodeWord c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 offset) := by
  rw [← reverse_load_word, ← reverse_load_word]
  congr 1
  apply read64_eq_of_cells
  intro i
  apply loading_keeps_outside c count extent
  intro stackHit
  apply c.stackInput _ ⟨stackHit, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.inputValid _ (by have := i.isLt; change _ < 64; omega)

set_option maxHeartbeats 1500000 in
theorem loading_low (s : State) : readWords (loadingMemory s 12) (low s).base = lowWords s.mem (input s).base := by
  have word (i : Nat) (index : i < 12) :
      (loadingMemory s 12).read64 ((low s).base + BitVec.ofNat 64 (8 * i)) = preparedWord s i :=
    writeWords_word (frameMem s 96#64) (low s).base (preparedWord s) 12 i index (by decide)
  have w0 := word 0 (by decide)
  have w1 := word 1 (by decide)
  have w2 := word 2 (by decide)
  have w3 := word 3 (by decide)
  have w4 := word 4 (by decide)
  have w5 := word 5 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5
  change Crypto.BlsFpNeg.Words.mk ((loadingMemory s 12).read64 (low s).base)
    ((loadingMemory s 12).read64 ((low s).base + 8#64))
    ((loadingMemory s 12).read64 ((low s).base + 16#64))
    ((loadingMemory s 12).read64 ((low s).base + 24#64))
    ((loadingMemory s 12).read64 ((low s).base + 32#64))
    ((loadingMemory s 12).read64 ((low s).base + 40#64)) = _
  rw [w0, w1, w2, w3, w4, w5]
  rfl

theorem high_address (s : State) : (high s).base = (low s).base + 48#64 := by
  simp [high, low, regionSlice, BitVec.add_assoc]

theorem loading_high (s : State) :
    readWords (loadingMemory s 12) (high s).base = highWords s.mem (input s).base := by
  have word (i : Nat) (index : i < 12) :=
    writeWords_word (frameMem s 96#64) (low s).base (preparedWord s) 12 i index (by decide)
  have w6 := word 6 (by decide)
  have w7 := word 7 (by decide)
  have w8 := word 8 (by decide)
  have w9 := word 9 (by decide)
  have w10 := word 10 (by decide)
  have w11 := word 11 (by decide)
  simp only [Nat.reduceMul] at w6 w7 w8 w9 w10 w11
  unfold readWords loadingMemory
  rw [high_address]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [w6, w7, w8, w9, w10, w11]
  simp (config := {decide := true}) [preparedWord, highWords]

end Crypto.BlsFpFromBytes64.ARM64
