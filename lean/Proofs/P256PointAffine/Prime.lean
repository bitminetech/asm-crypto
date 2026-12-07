import EthLib.Cryptography.Secp256r1.Field
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

namespace Crypto.P256.PointAffine

open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp)

/- The prime-field nodes of the Lucas certificate in the pinned EthLib
   Proofs/Secp256r1/Field.lean, applied directly to its operational field. -/

-- The certificates compute powers mod 256-bit numbers, deeper than the default.
set_option maxRecDepth 8000

/-- `6700417` is prime, with witness `5`. -/
private theorem prime_6700417 : Nat.Prime 6700417 :=
  Pratt.prime_of_lucas 6700417 5 [(2, 7), (3, 1), (17449, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `204061199` is prime, with witness `11`. -/
private theorem prime_204061199 : Nat.Prime 204061199 :=
  Pratt.prime_of_lucas 204061199 11 [(2, 1), (11, 1), (23, 1), (107, 1), (3769, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `34282281433` is prime, with witness `17`. -/
private theorem prime_34282281433 : Nat.Prime 34282281433 :=
  Pratt.prime_of_lucas 34282281433 17 [(2, 3), (3, 1), (7, 1), (204061199, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_204061199)
    (by decide) (by decide)

/-- `66417393611` is prime, with witness `6`. -/
private theorem prime_66417393611 : Nat.Prime 66417393611 :=
  Pratt.prime_of_lucas 66417393611 6 [(2, 1), (5, 1), (53, 1), (173, 1), (197, 1), (3677, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `11290956913871` is prime, with witness `13`. -/
private theorem prime_11290956913871 : Nat.Prime 11290956913871 :=
  Pratt.prime_of_lucas 11290956913871 13 [(2, 1), (5, 1), (17, 1), (66417393611, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_66417393611)
    (by decide) (by decide)

/-- `46076956964474543` is prime, with witness `5`. -/
private theorem prime_46076956964474543 : Nat.Prime 46076956964474543 :=
  Pratt.prime_of_lucas 46076956964474543 5 [(2, 1), (23, 1), (18169, 1), (78283, 1), (704251, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `774023187263532362759620327192479577272145303` is prime, with witness `3`. -/
private theorem prime_774023187263532362759620327192479577272145303 : Nat.Prime 774023187263532362759620327192479577272145303 :=
  Pratt.prime_of_lucas 774023187263532362759620327192479577272145303 3
    [(2, 1), (3, 2), (2411, 1), (34282281433, 1), (11290956913871, 1), (46076956964474543, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_34282281433
    · exact prime_11290956913871
    · exact prime_46076956964474543)
    (by decide) (by decide)

/-- `835945042244614951780389953367877943453916927241` is prime, with witness `11`. -/
private theorem prime_835945042244614951780389953367877943453916927241 : Nat.Prime 835945042244614951780389953367877943453916927241 :=
  Pratt.prime_of_lucas 835945042244614951780389953367877943453916927241 11
    [(2, 3), (3, 3), (5, 1), (774023187263532362759620327192479577272145303, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_774023187263532362759620327192479577272145303)
    (by decide) (by decide)

theorem modulus_prime : Nat.Prime Fp.modulus :=
  Pratt.prime_of_lucas Fp.modulus 6
    [(2, 1), (3, 1), (5, 2), (17, 1), (257, 1), (641, 1), (1531, 1), (65537, 1), (490463, 1),
     (6700417, 1), (835945042244614951780389953367877943453916927241, 1)] (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6700417
    · exact prime_835945042244614951780389953367877943453916927241)
    (by decide) (by decide)

instance : Fact (Nat.Prime Fp.modulus) := ⟨modulus_prime⟩

end Crypto.P256.PointAffine
