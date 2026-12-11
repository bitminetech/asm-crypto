import Proofs.BlsFp6NegStandard.Limbs

open Crypto.BlsFp6Neg
open Crypto.BlsFpNeg (Words modulus)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def belowCarry : Words := ⟨0xffffffffffffffff, 0, 0, 0, 0, 0⟩

private def vectors : List (Coefficients × Value) :=
  [(⟨⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩⟩, ((0, 0), (0, 0), (0, 0))),
   (⟨⟨top, zero⟩, ⟨one, top⟩, ⟨belowCarry, top⟩⟩,
    ((1, 0), (modulus - 1, 1), (modulus - (2 ^ 64 - 1), 1))),
   (⟨⟨top, belowCarry⟩, ⟨top, zero⟩, ⟨one, one⟩⟩,
    ((1, modulus - (2 ^ 64 - 1)), (1, 0), (modulus - 1, modulus - 1)))]

example : vectors.all (fun (a, expected) =>
    Crypto.BlsFp6NegStandard.ethlibReference a.bytes == expected && reference a.bytes == expected && (negateCoefficients a).values == expected) = true := by
  decide +kernel
