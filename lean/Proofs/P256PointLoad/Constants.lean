import Proofs.P256PointLoad.Arithmetic
import Proofs.P256ModMul.Montgomery
import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.P256.PointLoad

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (Modulus radix)

/-- Little-endian words in the field constants referenced by the linked function. -/
def primeWords : Words := ⟨0xffffffffffffffff, 0x00000000ffffffff, 0, 0xffffffff00000001⟩

def oneWords : Words := ⟨0x1, 0xffffffff00000000, 0xffffffffffffffff, 0x00000000fffffffe⟩

def encodingWords : Words := ⟨0x3, 0xfffffffbffffffff, 0xfffffffffffffffe, 0x00000004fffffffd⟩

def coefficientWords : Words := ⟨0xd89cdf6229c4bddf, 0xacf005cd78843090, 0xe5a220abf7212ed6, 0xdc30061d04874834⟩

theorem prime_words_value : primeWords.value = prime := by decide +kernel

theorem one_words_value : oneWords.value = montgomery 1 := by decide +kernel

theorem encoding_words_value : encodingWords.value = radix ^ 2 % prime := by decide +kernel

theorem coefficient_words_value : coefficientWords.value = montgomery coefficient := by decide +kernel

theorem modulus_inverse : Modulus primeWords.value 1 := by
  constructor <;> decide +kernel

theorem encoding_words_range : encodingWords.value < prime := by rw [encoding_words_value]; exact Nat.mod_lt _ primePositive

theorem coefficient_words_range : coefficientWords.value < prime := by rw [coefficient_words_value]; exact montgomery_range _

end Crypto.P256.PointLoad
