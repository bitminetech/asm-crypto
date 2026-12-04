import Proofs.BlsFpSub.Limbs

open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpSub (reference subtractResidues)
open EthLib.Base.ByteOrder (ofLE)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def radix : Words := ⟨0, 1, 0, 0, 0, 0⟩
private def large : Words := ⟨0, 0, 0, 0, 0, 1⟩
private def largest : Words := ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
  0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def vectors : List (Words × Words × Nat) :=
  [(zero, zero, 0), (one, zero, 1), (zero, one, modulus - 1), (largest, largest, 0),
   (one, largest, 2), (largest, one, modulus - 2), (zero, largest, 1),
   (radix, one, 2 ^ 64 - 1), (one, radix, modulus - 2 ^ 64 + 1), (large, one, 2 ^ 320 - 1)]

example : vectors.all (fun (a, b, expected) =>
    reference a.bytes b.bytes == expected && ofLE (subtractResidues a b).bytes == expected) = true := by
  decide +kernel
