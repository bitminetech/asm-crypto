import Reference.BlsG2Neg
import Proofs.BlsFp2Add.Limbs

open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsG2Neg

private def xCoordinate : Coefficients :=
  ⟨⟨1, 2, 3, 4, 5, 6⟩, ⟨8, 7, 6, 5, 4, 3⟩⟩
private def zCoordinate : Coefficients :=
  ⟨⟨6, 5, 4, 3, 2, 1⟩, ⟨1, 9, 3, 7, 5, 6⟩⟩
private def zero : Words := ⟨0, 0, 0, 0, 0, 0⟩
private def one : Words := ⟨1, 0, 0, 0, 0, 0⟩
private def high : Words := ⟨0, 0, 0, 0, 0, 1⟩
private def last : Words :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
    0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

private def vectors : List (Coefficients × (Nat × Nat)) :=
  [(⟨zero, zero⟩, (0, 0)),
   (⟨zero, one⟩, (0, modulus - 1)),
   (⟨one, zero⟩, (modulus - 1, 0)),
   (⟨last, high⟩, (1, modulus - 2 ^ 320)),
   (⟨high, last⟩, (modulus - 2 ^ 320, 1))]

example : vectors.all (fun (y, expected) =>
    let (x, negY, z) := reference ⟨xCoordinate.bytes, y.bytes, zCoordinate.bytes⟩
    decide ((x.c0, x.c1, negY, z.c0, z.c1) =
      (xCoordinate.bytes.c0, xCoordinate.bytes.c1, expected, zCoordinate.bytes.c0, zCoordinate.bytes.c1))) = true := by
  decide +kernel
