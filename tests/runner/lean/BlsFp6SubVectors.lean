import Proofs.BlsFp6SubStandard.EthLibAdapter

open Crypto.BlsFp6Sub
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
    ((modulus - 2, 1), (0, 0), (2 ^ 64 - 2, modulus - 2))),
   (⟨⟨top, belowCarry⟩, ⟨top, zero⟩, ⟨one, top⟩⟩,
    ⟨⟨top, one⟩, ⟨one, one⟩, ⟨top, top⟩⟩,
    ((0, 2 ^ 64 - 2), (modulus - 2, modulus - 1), (2, 0)))]

example : vectors.all (fun (a, b, expected) =>
    Crypto.BlsFp6SubStandard.ethlibReference a.bytes b.bytes == expected && (subtractCoefficients a b).values == expected) = true := by
  decide +kernel
