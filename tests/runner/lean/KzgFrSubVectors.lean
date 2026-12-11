import Reference.KzgFrSubEthLib
import Proofs.KzgFrSub.Limbs

open Crypto.Kzg.FrSub
open Crypto.P256.ModAdd (Words subtractResidues)
open EthLib.Base.ByteOrder (toLE)

private def vectors : List (Words × Words × Nat) :=
  let zero : Words := ⟨0, 0, 0, 0⟩
  let one : Words := ⟨1, 0, 0, 0⟩
  let high : Words := ⟨0, 0, 0, 1⟩
  let belowHigh : Words := ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0⟩
  let last : Words := ⟨0xffffffff00000000, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩
  [(zero, zero, 0), (zero, one, modulus - 1), (one, zero, 1),
   (last, last, 0), (zero, last, 1), (last, one, modulus - 2),
   (high, belowHigh, 1), (belowHigh, high, modulus - 1),
   (high, one, 2 ^ 192 - 1), (one, high, modulus + 1 - 2 ^ 192)]

example : vectors.all (fun (left, right, expected) =>
    referenceBytes (toLE 32 left.value) (toLE 32 right.value) == toLE 32 expected &&
      reference (toLE 32 left.value) (toLE 32 right.value) == expected &&
      (subtractResidues left right modulusWords).value == expected) = true := by
  decide +kernel
