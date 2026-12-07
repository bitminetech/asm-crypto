import Reference.P256PointAdd

open Crypto.P256.PointAdd (Point reference)
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

private def generator : Point Montgomery :=
  ⟨Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
    Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5,
    Montgomery.ofFin 1⟩

private def twiceGenerator : Fp × Fp :=
  (0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978,
   0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1)

private def asAffine (r : Point Montgomery) : Nat × Nat :=
  let inverse := Montgomery.inv r.z
  ((Montgomery.toFin (r.x * inverse)).val, (Montgomery.toFin (r.y * inverse)).val)

private def infinity : Point Montgomery :=
  ⟨Montgomery.ofFin 0, Montgomery.ofFin 1, Montgomery.ofFin 0⟩

-- The SEC 2 generator and independent affine P-256 addition results.
#guard asAffine (reference generator generator) == (twiceGenerator.1.val, twiceGenerator.2.val)
#guard asAffine (reference generator
  ⟨Montgomery.ofFin twiceGenerator.1, Montgomery.ofFin twiceGenerator.2, Montgomery.ofFin 1⟩) ==
  (0x5ecbe4d1a6330a44c8f7ef951d4bf165e6c6b721efada985fb41661bc6e7fd6c,
   0x8734640c4998ff7e374b06ce1a64a2ecd82ab036384fb83d9a79b127a27d5032)

-- Input order, independent rescaling, and the inverse-point edge case.
#guard asAffine (reference infinity generator) == asAffine generator
#guard asAffine (reference generator infinity) == asAffine generator
#guard (reference infinity infinity).z.raw.val == 0
#guard asAffine (reference generator
  ⟨Montgomery.ofFin 7 * generator.x, Montgomery.ofFin 7 * generator.y, Montgomery.ofFin 7⟩) ==
  (twiceGenerator.1.val, twiceGenerator.2.val)
#guard (reference generator
  ⟨generator.x, Montgomery.ofFin 0xb01cbd1c01e58065711814b583f061e9d431cca994cea1313449bf97c840ae0a,
   generator.z⟩).z.raw.val == 0
