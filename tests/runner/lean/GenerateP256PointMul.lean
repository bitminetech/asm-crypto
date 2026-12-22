import Proofs.P256PointMul.EthLibBridge

open Crypto.P256.PointMul
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Secp256r1 (Montgomery Fn)
open Crypto.P256.PointAdd (prime ethlibPoint)

private def emit (p : Point) (k : Nat) : IO Unit := do
  let result := reference k p
  unless ethlibPoint result == EthLib.Cryptography.Secp256r1.Point.mulBits 256 k (ethlibPoint p) do
    throw (IO.userError "P-256 point multiplication disagrees with EthLib")
  let row := (encode p).toList ++ (toLE 32 k).toList ++ (encode result).toList
  IO.println (String.intercalate " " (row.map (fun b => toString b.toNat)))

def main : IO Unit := do
  let gx := Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  let gy := Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  for n in [1, 7, 0, prime - 1] do
    let z := Montgomery.ofFin ⟨n % prime, Nat.mod_lt _ (by decide +kernel)⟩
    let p : Point := if n == 0 then infinity else ⟨gx * z, gy * z, z⟩
    for k in [0, 1, 2, 2^128, 2^255, Fn.modulus - 1, Fn.modulus, 2^256 - 1] do
      emit p k
