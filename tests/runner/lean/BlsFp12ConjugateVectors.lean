import Proofs.BlsFp12Conjugate.Halves
import Reference.BlsFp12ConjugateEthLib

open Crypto.BlsFp12Conjugate
open Crypto.BlsFpNeg (Words modulus)

private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def top : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩
private def belowCarry : Words := ⟨0xffffffffffffffff, 0, 0, 0, 0, 0⟩
private def zero6 : Fp6 := ⟨⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩⟩
private def low : Fp6 := ⟨⟨top, zero⟩, ⟨one, belowCarry⟩, ⟨zero, top⟩⟩
private def high : Fp6 := ⟨⟨zero, top⟩, ⟨one, belowCarry⟩, ⟨top, one⟩⟩
private def zeroValue : Crypto.BlsFp6Neg.Value := ((0, 0), (0, 0), (0, 0))
private def lowValue : Crypto.BlsFp6Neg.Value :=
  ((modulus - 1, 0), (1, 2 ^ 64 - 1), (0, modulus - 1))
private def highNegated : Crypto.BlsFp6Neg.Value :=
  ((0, 1), (modulus - 1, modulus - (2 ^ 64 - 1)), (1, modulus - 1))
private def vectors : List (Limbs × Value) :=
  [(⟨zero6, zero6⟩, (zeroValue, zeroValue)),
   (⟨low, zero6⟩, (lowValue, zeroValue)),
   (⟨zero6, high⟩, (zeroValue, highNegated)),
   (⟨low, high⟩, (lowValue, highNegated))]

example : vectors.all (fun (a, expected) =>
    ethlibReference a.bytes == expected && (conjugated a).values == expected) = true := by
  decide +kernel
