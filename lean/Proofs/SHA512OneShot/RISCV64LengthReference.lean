import Proofs.SHA512OneShot.RISCV64LengthEncoding
import Reference.SHA512Digest

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.SHA512Block.RISCV64 (reverseSeedLength)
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

theorem length_bigEndian_reference (s : CPU) (count : BitVec 64)
    (hi : s.reg 6#5 = count >>> 61) (lo : s.reg 5#5 = count <<< 3) (i : Fin 16) :
    (reverseSeedLength (littleLength s 8) (s.reg 28#5) 4).read8
      (s.reg 28#5 + BitVec.ofNat 64 i.val) = ((toBE 16 (8 * count.toNat)).get i).toBitVec := by
  rw [length_bigEndian, hi, lo, toBE_byte]
  split
  · rename_i first
    exact upperByte count ⟨i.val, first⟩
  · rename_i second
    let j : Fin 8 := ⟨i.val - 8, by have := i.isLt; omega⟩
    have exponent : 7 - j.val = 15 - i.val := by dsimp [j]; omega
    simpa only [exponent] using lowerByte count j

end Crypto.SHA512OneShot.RISCV64
