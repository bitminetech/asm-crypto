import Reference.Ed25519PointEncode
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace Crypto.Ed25519.PointDouble

open Crypto.Ed25519.PointEncode (prime)

-- Recursive Lucas certificates for the RFC 8032 field modulus.

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime479 : Nat.Prime 479 := by norm_num

private theorem prime32573 : Nat.Prime 32573 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 32573 2 [(2, 2), (17, 1), (479, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime479
  · decide +kernel
  · decide +kernel

private theorem prime65147 : Nat.Prime 65147 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 65147 2 [(2, 1), (32573, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact prime2
    · exact prime32573
  · decide +kernel
  · decide +kernel

private theorem prime353 : Nat.Prime 353 := by norm_num

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime487 : Nat.Prime 487 := by norm_num

private theorem prime57467 : Nat.Prime 57467 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 57467 2 [(2, 1), (59, 1), (487, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime59
    · exact prime487
  · decide +kernel
  · decide +kernel

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime131 : Nat.Prime 131 := by norm_num

private theorem prime132049 : Nat.Prime 132049 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 132049 26 [(2, 4), (3, 2), (7, 1), (131, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime131
  · decide +kernel
  · decide +kernel

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime3727 : Nat.Prime 3727 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 3727 3 [(2, 1), (3, 4), (23, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
  · decide +kernel
  · decide +kernel

private theorem prime1923133 : Nat.Prime 1923133 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 1923133 2 [(2, 2), (3, 1), (43, 1), (3727, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime3727
  · decide +kernel
  · decide +kernel

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime107 : Nat.Prime 107 := by norm_num

private theorem prime223 : Nat.Prime 223 := by norm_num

private theorem prime173 : Nat.Prime 173 := by norm_num

private theorem prime4153 : Nat.Prime 4153 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 4153 5 [(2, 3), (3, 1), (173, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime173
  · decide +kernel
  · decide +kernel

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime41 : Nat.Prime 41 := by norm_num

private theorem prime1723 : Nat.Prime 1723 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime41
  · decide +kernel
  · decide +kernel

private theorem prime430751 : Nat.Prime 430751 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 430751 17 [(2, 1), (5, 3), (1723, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1723
  · decide +kernel
  · decide +kernel

private theorem prime31757755568855353 : Nat.Prime 31757755568855353 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 31757755568855353 10 [(2, 3), (3, 1), (31, 1), (107, 1), (223, 1), (4153, 1), (430751, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime107
    · exact prime223
    · exact prime4153
    · exact prime430751
  · decide +kernel
  · decide +kernel

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime83 : Nat.Prime 83 := by norm_num

private theorem prime9463 : Nat.Prime 9463 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 9463 3 [(2, 1), (3, 1), (19, 1), (83, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime83
  · decide +kernel
  · decide +kernel

private theorem prime37853 : Nat.Prime 37853 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 37853 2 [(2, 2), (9463, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact prime2
    · exact prime9463
  · decide +kernel
  · decide +kernel

private theorem prime75707 : Nat.Prime 75707 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 75707 2 [(2, 1), (37853, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact prime2
    · exact prime37853
  · decide +kernel
  · decide +kernel

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime103 : Nat.Prime 103 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime991 : Nat.Prime 991 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
  · decide +kernel
  · decide +kernel

private theorem prime8574133 : Nat.Prime 8574133 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 8574133 2 [(2, 2), (3, 1), (7, 1), (103, 1), (991, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime103
    · exact prime991
  · decide +kernel
  · decide +kernel

private theorem prime1919519569386763 : Nat.Prime 1919519569386763 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 1919519569386763 2 [(2, 1), (3, 1), (7, 1), (19, 1), (47, 2), (127, 1), (8574133, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime47
    · exact prime127
    · exact prime8574133
  · decide +kernel
  · decide +kernel

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime29 : Nat.Prime 29 := by norm_num

private theorem prime2437 : Nat.Prime 2437 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 2437 2 [(2, 2), (3, 1), (7, 1), (29, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime29
  · decide +kernel
  · decide +kernel

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime419 : Nat.Prime 419 := by norm_num

private theorem prime569003 : Nat.Prime 569003 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 569003 2 [(2, 1), (7, 1), (97, 1), (419, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime97
    · exact prime419
  · decide +kernel
  · decide +kernel

private theorem prime2773320623 : Nat.Prime 2773320623 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 2773320623 5 [(2, 1), (2437, 1), (569003, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime2437
    · exact prime569003
  · decide +kernel
  · decide +kernel

private theorem prime72106336199 : Nat.Prime 72106336199 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 72106336199 7 [(2, 1), (13, 1), (2773320623, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime2773320623
  · decide +kernel
  · decide +kernel

private theorem prime75445702479781427272750846543864801 : Nat.Prime 75445702479781427272750846543864801 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 75445702479781427272750846543864801 7 [(2, 5), (3, 2), (5, 2), (75707, 1), (1919519569386763, 1), (72106336199, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime75707
    · exact prime1919519569386763
    · exact prime72106336199
  · decide +kernel
  · decide +kernel

private theorem prime74058212732561358302231226437062788676166966415465897661863160754340907 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas 74058212732561358302231226437062788676166966415465897661863160754340907 2 [(2, 1), (3, 1), (353, 1), (57467, 1), (132049, 1), (1923133, 1), (31757755568855353, 1), (75445702479781427272750846543864801, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime353
    · exact prime57467
    · exact prime132049
    · exact prime1923133
    · exact prime31757755568855353
    · exact prime75445702479781427272750846543864801
  · decide +kernel
  · decide +kernel

theorem modulusPrime : Nat.Prime prime := by
  apply EthLib.Cryptography.Pratt.prime_of_lucas prime 2 [(2, 2), (3, 1), (65147, 1), (74058212732561358302231226437062788676166966415465897661863160754340907, 1)]
  · decide +kernel
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime65147
    · exact prime74058212732561358302231226437062788676166966415465897661863160754340907
  · decide +kernel
  · decide +kernel

instance : Fact (Nat.Prime prime) := ⟨modulusPrime⟩

end Crypto.Ed25519.PointDouble
