import Proofs.BlsFpNeg.Limbs

open Crypto.BlsFpNeg
open EthLib.Base.ByteOrder (ofLE)

private def vectors : List (Words × Nat) :=
  [(⟨0, 0, 0, 0, 0, 0⟩, 0), (⟨1, 0, 0, 0, 0, 0⟩, modulus - 1),
   (⟨0, 1, 0, 0, 0, 0⟩, modulus - 2 ^ 64),
   (⟨0, 0, 0, 0, 0, 1⟩, modulus - 2 ^ 320),
   (⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
      0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩, 1),
   (⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
      0xffffffffffffffff, 0xffffffffffffffff, 0⟩, modulus - (2 ^ 320 - 1))]

example : vectors.all (fun (input, expected) =>
    reference input.bytes == expected && ofLE (negateWords input).bytes == expected) = true := by
  decide +kernel
