import Proofs.BlsFp2Sub.Limbs
import Reference.BlsFp2SubStandard

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Sub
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
   (⟨top, one⟩, ⟨one, one⟩, (modulus - 2, 0)),
   (⟨one, top⟩, ⟨one, one⟩, (0, modulus - 2)),
   (⟨top, carry⟩, ⟨top, one⟩, (0, 2 ^ 320 - 2)),
   (⟨carry, top⟩, ⟨one, top⟩, (2 ^ 320 - 2, 0))]

example : vectors.all (fun (a, b, expected) =>
    let diff := subtractCoefficients a b
    reference a.bytes b.bytes == expected &&
      Crypto.BlsFp2SubStandard.ethlibReference a.bytes b.bytes == expected &&
      (ofLE diff.c0.bytes, ofLE diff.c1.bytes) == expected) = true := by
  decide +kernel
