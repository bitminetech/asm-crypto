import Reference.P256PointAffineEthLib

open Crypto.P256.PointAffine
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Secp256r1 (Montgomery)

private def residue (n : Nat) := ofResidue (n % prime) (Nat.mod_lt _ (by decide +kernel))

private def emit (a : Point) : IO Unit := do
  let result := reference a
  unless result == ethlibPair (ethlibPoint a) do
    throw (IO.userError "P-256 affine conversion disagrees with EthLib")
  let row := (toLE 32 a.x.raw.val).toList ++ (toLE 32 a.y.raw.val).toList ++
    (toLE 32 a.z.raw.val).toList ++ (encode result).toList
  IO.println (String.intercalate " " (row.map (fun b => toString b.toNat)))

def main : IO Unit := do
  let gx := Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  let gy := Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  for n in [1, 7, 0, prime - 1] do
    let z := Montgomery.ofFin ⟨n % prime, Nat.mod_lt _ (by decide +kernel)⟩
    let p : Point := if n == 0 then ⟨Montgomery.ofFin 0, Montgomery.ofFin 1, z⟩ else ⟨gx * z, gy * z, z⟩
    emit p
  let edge := #[0, 1, 2, 2^32, 2^64 - 1, 2^64, 2^128 - 1, 2^128, 2^192 - 1, 2^192,
                prime / 2, prime / 2 + 1, 2^255, prime - 3, prime - 2, prime - 1]
  for i in [:16] do
    for j in [:16] do
      emit ⟨residue edge[i]!, residue edge[(i + 5*j) % 16]!, residue edge[j]!⟩
