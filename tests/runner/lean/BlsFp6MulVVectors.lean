import Proofs.BlsFp6MulV.Limbs
import Reference.BlsFp6MulVStandard

open Crypto.BlsFp6MulV
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp6Neg (Coefficients Value)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def belowCarry : Words := ⟨0xffffffffffffffff, 0, 0, 0, 0, 0⟩

private def vectors : List (Coefficients × Value) :=
  [(⟨⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩⟩, ((0, 0), (0, 0), (0, 0))),
   (⟨⟨one, zero⟩, ⟨top, one⟩, ⟨zero, top⟩⟩, ((1, modulus - 1), (1, 0), (modulus - 1, 1))),
   (⟨⟨top, one⟩, ⟨one, belowCarry⟩, ⟨top, top⟩⟩,
    ((0, modulus - 2), (modulus - 1, 1), (1, 2 ^ 64 - 1))),
   (⟨⟨one, one⟩, ⟨zero, top⟩, ⟨one, belowCarry⟩⟩,
    ((modulus - (2 ^ 64 - 2), 2 ^ 64), (1, 1), (0, modulus - 1)))]

example : vectors.all (fun (a, expected) =>
    reference a.bytes == expected && Crypto.BlsFp6MulVStandard.ethlibReference a.bytes == expected &&
    (rotate a).values == expected) = true := by
  decide +kernel
