import Reference.BlsG1Neg
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsG1Neg

private def xCoordinate : FieldElement := (⟨1, 2, 3, 4, 5, 6⟩ : Words).bytes
private def zCoordinate : FieldElement := (⟨6, 5, 4, 3, 2, 1⟩ : Words).bytes
private def vectors : List (Words × Nat) :=
  [(⟨0, 0, 0, 0, 0, 0⟩, 0),
   (⟨1, 0, 0, 0, 0, 0⟩, modulus - 1),
   (⟨0, 0, 0, 0, 0, 1⟩, modulus - 2 ^ 320),
   (⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
      0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩, 1)]

example : vectors.all (fun (y, expected) =>
    decide (reference ⟨xCoordinate, y.bytes, zCoordinate⟩ = (xCoordinate, expected, zCoordinate))) = true := by
  decide +kernel
