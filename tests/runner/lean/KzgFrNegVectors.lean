import Proofs.KzgFrNeg.Limbs

open Crypto.KzgFrNeg
open Crypto.X25519.Add (Words.bytes)
open EthLib.Base.ByteOrder (ofLE)

private def vectors : List (Words × Nat) :=
  [(⟨0, 0, 0, 0⟩, 0), (⟨1, 0, 0, 0⟩, modulus - 1),
   (⟨0, 1, 0, 0⟩, modulus - 2 ^ 64),
   (⟨0, 0, 0, 1⟩, modulus - 2 ^ 192),
   (⟨0xffffffff00000000, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩, 1),
   (⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0⟩, modulus - (2 ^ 192 - 1))]

example : vectors.all (fun (input, expected) =>
    reference input.bytes == expected && ofLE (negateWords input).bytes == expected) = true := by
  decide +kernel
