import Reference.P256PointDoubleEthLib

open Crypto.P256.PointDouble (Point reference)
open EthLib.Cryptography.Secp256r1 (Montgomery)

private def generatorX : Montgomery :=
  Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def generatorY : Montgomery :=
  Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def asAffine (r : Point Montgomery) : Nat × Nat :=
  let inverse := Montgomery.inv r.z
  ((Montgomery.toFin (r.x * inverse)).val, (Montgomery.toFin (r.y * inverse)).val)

-- SEC 2 v2 §2.4.2 generator, doubled with the affine formula in SEC 1 v2 §2.2.1.
private def twiceGenerator : Nat × Nat :=
  (0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978,
   0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1)

#guard asAffine (reference ⟨generatorX, generatorY, Montgomery.ofFin 1⟩) == twiceGenerator

-- Rescale the three homogeneous coordinates by the same nonzero field element.
private def scale : Montgomery := Montgomery.ofFin 7
#guard asAffine (reference ⟨scale * generatorX, scale * generatorY, scale⟩) == twiceGenerator

-- The conventional homogeneous representation of the point at infinity.
#guard (reference ⟨Montgomery.ofFin 0, Montgomery.ofFin 1, Montgomery.ofFin 0⟩).z.raw.val == 0

-- Compare the local homogeneous result directly with the pinned SEC 1 addition.
#guard Crypto.P256.PointDouble.ethlibPoint
    (reference ⟨generatorX, generatorY, Montgomery.ofFin 1⟩) ==
  EthLib.Cryptography.Secp256r1.Point.generator + EthLib.Cryptography.Secp256r1.Point.generator
#guard Crypto.P256.PointDouble.ethlibPoint
    (reference ⟨scale * generatorX, scale * generatorY, scale⟩) ==
  EthLib.Cryptography.Secp256r1.Point.generator + EthLib.Cryptography.Secp256r1.Point.generator
#guard Crypto.P256.PointDouble.ethlibPoint
    (reference ⟨Montgomery.ofFin 0, Montgomery.ofFin 1, Montgomery.ofFin 0⟩) ==
  EthLib.Cryptography.Secp256r1.Point.infinity
