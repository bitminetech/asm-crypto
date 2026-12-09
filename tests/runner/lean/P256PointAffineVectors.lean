import Proofs.P256PointAffine.Arithmetic
import Reference.P256PointAffineEthLib

open Crypto.P256.PointAffine

private def coordinate (n : Nat) :=
  ofResidue (Crypto.P256.ModPow.encodeMont prime n) (Nat.mod_lt _ (by decide +kernel))

private def scaled (x y z : Nat) : Point :=
  ⟨coordinate (x * z), coordinate (y * z), coordinate z⟩

private def x : Nat :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

private def y : Nat :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

example : reference (scaled x y 1) = (x, y) := by decide +kernel
example : reference (scaled x y 7) = (x, y) := by decide +kernel
example : reference ⟨coordinate x, coordinate y, coordinate 0⟩ = (0, 0) := by decide +kernel
example : reference (scaled 0 0 1) = (0, 0) := by decide +kernel

example : ethlibPair (ethlibPoint (scaled x y 7)) = (x, y) := by decide +kernel
example : ethlibPoint ⟨coordinate x, coordinate y, coordinate 0⟩ =
    EthLib.Cryptography.Secp256r1.Point.infinity := by decide +kernel

#eval IO.println "P-256 affine reference vectors PASS (generator, rescaling, infinity, canonical unvalidated coordinates)"
