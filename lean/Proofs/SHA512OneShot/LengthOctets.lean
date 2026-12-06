import Proofs.ARM64.ImportedPaddingFinish
import Proofs.HMACSHA256.ARM64Memory
import Reference.SHA512Digest
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Crypto.SHA512OneShot

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)
open Crypto.ARM64.Imported (rev64_byte)
open EthLib.Base.ByteOrder (toBE)

private theorem upperByte (count : BitVec 64) (i : Fin 8) :
    ((count >>> 61) >>> (8 * (7 - i.val))).setWidth 8 =
      BitVec.ofNat 8 (8 * count.toNat / 256 ^ (15 - i.val)) := by
  apply BitVec.eq_of_toNat_eq
  fin_cases i <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;>
    omega

private theorem lowerByte (count : BitVec 64) (i : Fin 8) :
    ((count <<< 3) >>> (8 * (7 - i.val))).setWidth 8 =
      BitVec.ofNat 8 (8 * count.toNat / 256 ^ (7 - i.val)) := by
  apply BitVec.eq_of_toNat_eq
  fin_cases i <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;>
    omega

private theorem toBE_byte (value : Nat) (i : Fin 16) :
    ((toBE 16 value).get i).toBitVec = BitVec.ofNat 8 (value / 256 ^ (15 - i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [toBE, toBE.go, Vector.get, UInt8.ofNat, Nat.div_div_eq_div_mul]

def encodedLengthMemory (m : Arm64.Memory) (p count : Word) : Arm64.Memory :=
  (m.write64 p (Arm64.rev64 (count >>> 61))).write64 (p + 8#64) (Arm64.rev64 (count <<< 3))

private theorem encodedLengthWords (m : Arm64.Memory) (p count : Word) :
    encodedLengthMemory m p count =
      writeWords m p (fun i => Arm64.rev64 (if i = 0 then count >>> 61 else count <<< 3)) 2 := by
  simp only [encodedLengthMemory, writeWords, Nat.mul_zero, Nat.mul_one,
    if_true, if_neg (by decide : (1 : Nat) ≠ 0), BitVec.add_zero]

theorem encodedLength_outside (m : Arm64.Memory) (p count addr : Word) (apart : 16 ≤ (addr - p).toNat) :
    (encodedLengthMemory m p count).cells addr = m.cells addr := by
  rw [encodedLengthWords]
  exact writeWords_outside _ _ _ 2 _ apart

private theorem wordOctet (word : Word) (j : Fin 8) :
    (Arm64.rev64 word).extractLsb' (8 * j.val) 8 = (word >>> (8 * (7 - j.val))).setWidth 8 := by
  rw [rev64_byte]
  rfl

theorem encodedLength_bytes (m : Arm64.Memory) (p count : Word) (i : Fin 16) :
    (encodedLengthMemory m p count).read8 (p + BitVec.ofNat 64 i.val) = ((toBE 16 (8 * count.toNat)).get i).toBitVec := by
  rw [encodedLengthWords, toBE_byte]
  by_cases first : i.val < 8
  · let byte : Fin 8 := ⟨i.val, first⟩
    have exactAddr : p + BitVec.ofNat 64 i.val = p + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 byte.val := by
      simp only [byte, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [exactAddr, writeWords_byte _ _ _ 2 0 byte (by decide) (by decide), if_pos rfl, wordOctet]
    exact upperByte count byte
  · let byte : Fin 8 := ⟨i.val - 8, by have := i.isLt; omega⟩
    have offset : 8 * 1 + byte.val = i.val := by dsimp [byte]; omega
    have exactAddr : p + BitVec.ofNat 64 i.val = p + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 byte.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [exactAddr, writeWords_byte _ _ _ 2 1 byte (by decide) (by decide),
      if_neg (by decide : (1 : Nat) ≠ 0), wordOctet]
    have exponent : 7 - byte.val = 15 - i.val := by dsimp [byte]; omega
    simpa only [exponent] using lowerByte count byte

end Crypto.SHA512OneShot
