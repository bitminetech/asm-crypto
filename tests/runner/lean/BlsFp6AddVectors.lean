import Proofs.BlsFp6AddStandard.EthLibAdapter

open Crypto.BlsFp6Add
open Crypto.BlsFpNeg (Words modulus)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def belowCarry : Words := ⟨0xffffffffffffffff, 0, 0, 0, 0, 0⟩

private def vectors : List (Coefficients × Coefficients × Value) :=
  [(⟨⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩⟩,
    ⟨⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩⟩, ((0, 0), (0, 0), (0, 0))),
   (⟨⟨top, zero⟩, ⟨one, top⟩, ⟨belowCarry, top⟩⟩,
    ⟨⟨one, top⟩, ⟨one, top⟩, ⟨one, one⟩⟩,
    ((0, modulus - 1), (2, modulus - 2), (2 ^ 64, 0))),
   (⟨⟨top, belowCarry⟩, ⟨top, zero⟩, ⟨one, top⟩⟩,
    ⟨⟨top, one⟩, ⟨one, one⟩, ⟨top, top⟩⟩,
    ((modulus - 2, 2 ^ 64), (0, 1), (0, modulus - 2)))]

example : vectors.all (fun (a, b, expected) =>
    Crypto.BlsFp6AddStandard.ethlibReference a.bytes b.bytes == expected && (addCoefficients a b).values == expected) = true := by
  decide +kernel
