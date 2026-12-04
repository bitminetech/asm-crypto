import Proofs.KzgFrAdd.Limbs

open Crypto.Kzg.FrAdd
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.P256.ModAdd (Words selectLimbs)
open EthLib.Base.ByteOrder (toLE)

private def vectors : List (Words × Words × Nat) :=
  let zero : Words := ⟨0, 0, 0, 0⟩
  let one : Words := ⟨1, 0, 0, 0⟩
  let high : Words := ⟨0, 0, 0, 1⟩
  let belowHigh : Words := ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0⟩
  let last : Words := ⟨0xffffffff00000000, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩
  [(zero, zero, 0), (zero, last, modulus - 1), (last, zero, modulus - 1),
   (last, one, 0), (last, last, modulus - 2), (one, one, 2),
   (belowHigh, one, 2 ^ 192), (high, high, 2 ^ 193),
   (belowHigh, high, 2 ^ 193 - 1), (last, high, 2 ^ 192 - 1)]

example : vectors.all (fun (left, right, expected) =>
    referenceBytes (toLE 32 left.value) (toLE 32 right.value) == toLE 32 expected &&
      (selectLimbs left right modulusWords).value == expected) = true := by
  decide +kernel
