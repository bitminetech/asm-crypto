import Reference.P256PointMul

open Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Montgomery)

private def gx : Fin Crypto.P256.PointAdd.prime :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

private def gy : Fin Crypto.P256.PointAdd.prime :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def generator : Point := ⟨Montgomery.ofFin gx, Montgomery.ofFin gy, Montgomery.ofFin 1⟩

private def hasAffineCoordinates (p : Point) (x y : Fin Crypto.P256.PointAdd.prime) : Bool :=
  let z := p.z.toFin
  z != 0 && p.x.toFin == x * z && p.y.toFin == y * z

#eval do
  let zero := reference 0 generator
  unless zero.x.toFin == 0 && zero.y.toFin == 1 && zero.z.toFin == 0 do
    throw (IO.userError "0 times the P-256 generator is not projective infinity")
  unless hasAffineCoordinates (reference 1 generator) gx gy do
    throw (IO.userError "1 times the P-256 generator does not match the generator")
  unless hasAffineCoordinates (reference 2 generator)
      0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978
      0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1 do
    throw (IO.userError "2 times the P-256 generator does not match the known affine coordinates")
  IO.println "P-256 scalar multiplication reference vectors PASS (scalars 0, 1, 2)"
