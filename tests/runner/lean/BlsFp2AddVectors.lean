import Proofs.BlsFp2Add.Limbs
import Reference.BlsFp2AddStandard

open Crypto.BlsFp2Add
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Base.ByteOrder (ofLE)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def carry : Words :=
  ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0⟩

private def vectors : List (Coefficients × Coefficients × (Nat × Nat)) :=
  [(⟨zero, zero⟩, ⟨zero, zero⟩, (0, 0)),
   (⟨top, one⟩, ⟨one, one⟩, (0, 2)),
   (⟨one, top⟩, ⟨one, one⟩, (2, 0)),
   (⟨top, carry⟩, ⟨top, one⟩, (modulus - 2, 2 ^ 320)),
   (⟨carry, top⟩, ⟨one, top⟩, (2 ^ 320, modulus - 2))]

example : vectors.all (fun (a, b, expected) =>
    let sum := addCoefficients a b
    reference a.bytes b.bytes == expected &&
      Crypto.BlsFp2AddStandard.ethlibReference a.bytes b.bytes == expected &&
      (ofLE sum.c0.bytes, ofLE sum.c1.bytes) == expected) = true := by
  decide +kernel
