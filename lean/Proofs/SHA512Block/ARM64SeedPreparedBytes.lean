import Proofs.SHA512Block.ARM64InputLoop
import Proofs.SHA512Block.ARM64SeedCompressionCall
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded read8_of_cell read8_write8 address_delta byte128_address_inj
  read8_write64_outside_ne write64_byte)
open Crypto.Reference.SHA512Block (Word seedBlock)
open Crypto.SHA512Block (paddedSeed blockFromBytes seedBlock_bytes wellOrderedBytes)

def markerRun (s : Arm64.State) := runDecoded seedMarkerCode s
def finalPadRun (s : Arm64.State) := zeroSeedBuffer (markerRun s)

def unloadedPadByte (seed : Vector UInt8 32) (i : Nat) : BitVec 8 :=
  if i < 32 then seed[i]!.toBitVec else if i = 32 then 128#8 else 0#8

private theorem bitAddress (base : Word) (i : Fin 128) :
    (base + BitVec.ofNat 64 i.val - base).toNat = i.val := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finalPad_bytes (s : Arm64.State) (seed : Vector UInt8 32) (mark : SeedMarkerGrants s)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (writable : ∀ i, 33 ≤ i → i < 128 → (markerRun s).mem.canWrite
      ((markerRun s).readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (i : Fin 128) : (finalPadRun s).mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = unloadedPadByte seed i.val := by
  let start := markerRun s
  let done := seedZeroPrefix start 95
  let p := s.readReg64 .x21
  have pre : SeedMarkerView s start := seedMarker_effect s mark
  have pad := seedZeroPrefix_effect start pre.cursor writable 95 (by decide)
  have test := zeroTest_effect done ⟨128, by decide⟩ pad.cursor
  change (runDecoded zeroTestCode done).mem.read8 (p + BitVec.ofNat 64 i.val) = _
  rw [test.mem]
  by_cases early : i.val < 33
  · have prior := pad.outside (p + BitVec.ofNat 64 i.val) (.inl (by rw [pre.buffer, bitAddress p]; exact early))
    rw [read8_of_cell _ prior, pre.memory, read8_write8]
    by_cases marker : i.val = 32
    · simp [p, marker, unloadedPadByte]
    · have separated : p + BitVec.ofNat 64 i.val ≠ p + 32#64 := by
        exact fun same => marker ((byte128_address_inj p i ⟨32, by decide⟩).mp same)
      have lo : i.val < 32 := by omega
      rw [if_neg separated]
      exact (copied ⟨i.val, lo⟩).trans (by simp [unloadedPadByte, lo, getElem!_pos])
  · have trailing : 33 ≤ i.val := by omega
    have zero := pad.zeroed i.val trailing i.isLt
    rw [pre.buffer] at zero
    rw [zero]
    simp [unloadedPadByte, show ¬ i.val < 32 by omega, show i.val ≠ 32 by omega]

private theorem byteApart (base : Word) (i : Fin 128) (off : Nat) (offset : off + 8 ≤ 128)
    (different : i.val < off ∨ off + 8 ≤ i.val) :
    ∀ k : Fin 8, base + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 off + BitVec.ofNat 64 k.val := by
  intro k same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := (byte128_address_inj base i ⟨off + k.val, by have := k.isLt; omega⟩).mp same
  change i.val = off + k.val at eq
  have := k.isLt
  omega

private theorem word_atByte (base : Word) (i : Fin 128) (off : Nat) (lo : off ≤ i.val) :
    base + BitVec.ofNat 64 i.val = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (i.val - off) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]

private theorem bytesHighZero : ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 := by decide +kernel
private theorem bytesLowLength : ∀ k : Fin 8,
    (0x0001000000000000#64).extractLsb' (8 * k.val) 8 = if k.val = 6 then 1#8 else 0#8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finalLength_bytes (s : Arm64.State) (seed : Vector UInt8 32) (ready : SeedLengthGrants s)
    (bytes : ∀ i : Fin 128, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = unloadedPadByte seed i.val)
    (i : Fin 128) : (seedLengthRun s).mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) =
      (paddedSeed seed)[i.val].toBitVec := by
  let p := s.readReg64 .x21
  have mem := (seedLength_effect s ready).memory
  rw [mem]
  by_cases low : i.val < 112
  · rw [read8_write64_outside_ne _ _ _ _ (byteApart p i 120 (by decide) (.inl (by omega))),
      read8_write64_outside_ne _ _ _ _ (byteApart p i 112 (by decide) (.inl low)), bytes i]
    simp [unloadedPadByte, paddedSeed, show i.val ≠ 126 by omega]
    split
    · rfl
    · split <;> rfl
  · by_cases high : i.val < 120
    · let j : Fin 8 := ⟨i.val - 112, by omega⟩
      rw [read8_write64_outside_ne _ _ _ _ (byteApart p i 120 (by decide) (.inl high))]
      have location : p + BitVec.ofNat 64 i.val = (p + 112#64) + BitVec.ofNat 64 j.val :=
        word_atByte p i 112 (by omega)
      rw [location, write64_byte, bytesHighZero]
      simp [paddedSeed, show ¬i.val < 32 by omega, show i.val ≠ 32 by omega, show i.val ≠ 126 by omega]
    · let j : Fin 8 := ⟨i.val - 120, by have := i.isLt; omega⟩
      have location : p + BitVec.ofNat 64 i.val = (p + 120#64) + BitVec.ofNat 64 j.val :=
        word_atByte p i 120 (by omega)
      rw [location, write64_byte, bytesLowLength]
      have byte : j.val = 6 ↔ i.val = 126 := by dsimp [j]; omega
      rw [if_congr byte rfl rfl]
      simp only [paddedSeed, Vector.getElem_ofFn, if_neg (show ¬i.val < 32 by omega),
        if_neg (show i.val ≠ 32 by omega)]
      split <;> rfl

set_option maxRecDepth 8192 in
theorem preparedBlock_reference (s : Arm64.State) (seed : Vector UInt8 32)
    (bytes : ∀ i : Fin 128, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (paddedSeed seed)[i.val].toBitVec) : initialBlock s = seedBlock seed := by
  rw [← seedBlock_bytes seed]
  apply Vector.ext
  intro i inside
  simp only [initialBlock, blockFromBytes, Vector.getElem_ofFn, inputWords, wellOrderedBytes]
  congr 2
  apply List.map_congr_left
  intro j member
  have within := List.mem_range.mp member
  let k : Fin 128 := ⟨8 * i + j, by omega⟩
  have address : s.readReg64 .x1 + Crypto.SHA512Block.RISCV64.wordOffset i + BitVec.ofNat 64 j =
      s.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, Crypto.SHA512Block.RISCV64.wordOffset, ← BitVec.ofNat_add]
  rw [address, bytes k, UInt8.ofBitVec_toBitVec, getElem!_pos _ _ (by omega)]

end Crypto.SHA512Block.ARM64
