import Proofs.P256PointAdd.EthLibBridge

open Crypto.P256.PointAdd
open EthLib.Cryptography.Secp256r1 (Montgomery)

private def residue (n : Nat) := ofResidue (n % prime) (Nat.mod_lt _ (by decide +kernel))

private def emit (a b : Point Montgomery) : IO Unit := do
  let result := reference a b
  let row := (encode a).toList ++ (encode b).toList ++ (encode result).toList
  IO.println (String.intercalate " " (row.map (fun b => toString b.toNat)))

def main : IO Unit := do
  let gx := Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  let gy := Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  for n in [1, 7, 0, prime - 1] do
    let z := Montgomery.ofFin ⟨n % prime, Nat.mod_lt _ (by decide +kernel)⟩
    let p : Point Montgomery := if n == 0 then ⟨Montgomery.ofFin 0, Montgomery.ofFin 1, z⟩ else ⟨gx * z, gy * z, z⟩
    let q : Point Montgomery := if n == prime - 1 then ⟨gx, Montgomery.ofFin 0 - gy, Montgomery.ofFin 1⟩ else ⟨gx, gy, Montgomery.ofFin 1⟩
    unless ethlibPoint (reference p q) == ethlibPoint p + ethlibPoint q do
      throw (IO.userError "P-256 addition disagrees with EthLib")
    emit p q
  let edge := #[0, 1, 2, 2^32, 2^64 - 1, 2^64, 2^128 - 1, 2^128, 2^192 - 1, 2^192,
                prime / 2, prime / 2 + 1, 2^255, prime - 3, prime - 2, prime - 1]
  for i in [:16] do
    for j in [:16] do
      emit ⟨residue edge[i]!, residue edge[(i + 5*j) % 16]!, residue edge[j]!⟩
        ⟨residue edge[(j+3) % 16]!, residue edge[(i+2*j) % 16]!, residue edge[(i+11) % 16]!⟩
