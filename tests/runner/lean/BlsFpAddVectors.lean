import Proofs.BlsFpAdd.Limbs

open Crypto.BlsFpAdd
open Crypto.BlsFpNeg (Words)
open EthLib.Base.ByteOrder (ofLE)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩

private def modulusMinusOne : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

private def vectors : List (Words × Words × Nat) :=
  [(zero, zero, 0), (modulusMinusOne, zero, Crypto.BlsFpNeg.modulus - 1),
   (modulusMinusOne, one, 0), (one, modulusMinusOne, 0),
   (modulusMinusOne, modulusMinusOne, Crypto.BlsFpNeg.modulus - 2),
   (⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
     0xffffffffffffffff, 0xffffffffffffffff, 0⟩, one, 2 ^ 320)]

example : vectors.all (fun (a, b, expected) =>
    reference a.bytes b.bytes == expected && ofLE (addResidues a b).bytes == expected) = true := by
  decide +kernel
