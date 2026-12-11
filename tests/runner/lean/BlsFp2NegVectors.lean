import Proofs.BlsFp2NegStandard.Limbs

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2NegStandard
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Base.ByteOrder (ofLE)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def boundary : Words := ⟨0, 1, 0, 0, 0, 0⟩

private def vectors : List (Coefficients × (Nat × Nat)) :=
  [(⟨zero, zero⟩, (0, 0)),
   (⟨top, one⟩, (1, modulus - 1)),
   (⟨one, top⟩, (modulus - 1, 1)),
   (⟨boundary, zero⟩, (modulus - 2 ^ 64, 0)),
   (⟨zero, boundary⟩, (0, modulus - 2 ^ 64))]

example : vectors.all (fun (a, expected) =>
    let out := negateCoefficients a
    ethlibReference a.bytes == expected &&
    reference a.bytes == expected &&
      (ofLE out.c0.bytes, ofLE out.c1.bytes) == expected) = true := by
  decide +kernel
