import Proofs.KzgFrInverse.PowBits
import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.Kzg.FrInverse

open Crypto.P256.ModAdd (Words)

def exponentWord : Nat → BitVec 64
  | 0 => 0xfffffffeffffffff
  | 1 => 0x53bda402fffe5bfe
  | 2 => 0x3339d80809a1d805
  | _ => 0x73eda753299d7d48

def oneWords : Words :=
  ⟨0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f⟩

theorem one_words_value : oneWords.value = radix % Crypto.Kzg.FrSub.modulus := by decide +kernel

theorem exponent_word_value (limb : Nat) (fit : limb < 4) :
    (exponentWord limb).toNat = (inverseExponent / 2 ^ (64 * limb)) % 2 ^ 64 := by
  interval_cases limb <;> decide +kernel

theorem exponent_bit (index : Nat) (range : index < 256) :
    (exponentWord (index / 64)).getLsbD (index % 64) = inverseExponent.testBit index := by
  have limb : index / 64 < 4 := by omega
  unfold BitVec.getLsbD
  rw [exponent_word_value _ limb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have within : index % 64 < 64 := Nat.mod_lt _ (by decide)
  have parts : index % 64 + 64 * (index / 64) = index := Nat.mod_add_div _ _
  simp [within, parts]

theorem second_scan_bit : inverseExponent.testBit 254 = true := by decide +kernel

theorem leading_scan_bit : inverseExponent.testBit 255 = false := inverse_exponent_bits.1

end Crypto.Kzg.FrInverse
