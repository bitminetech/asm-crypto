import Proofs.BlsFp2MulNr.Limbs
import Reference.BlsFp2MulNrStandard

open Crypto.BlsFp2MulNr
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Add (Coefficients)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def belowCarry : Words := ⟨0xffffffffffffffff, 0, 0, 0, 0, 0⟩

private def vectors : List (Coefficients × (Nat × Nat)) :=
  [(⟨zero, zero⟩, (0, 0)),
   (⟨one, zero⟩, (1, 1)),
   (⟨zero, top⟩, (1, modulus - 1)),
   (⟨top, top⟩, (0, modulus - 2)),
   (⟨belowCarry, one⟩, (2 ^ 64 - 2, 2 ^ 64)),
   (⟨one, belowCarry⟩, (modulus - (2 ^ 64 - 2), 2 ^ 64))]

example : vectors.all (fun (a, expected) =>
    Crypto.BlsFp2MulNrStandard.ethlibReference a.bytes == expected &&
    reference a.bytes == expected && (multiplyNonresidue a).values == expected) = true := by
  decide +kernel
