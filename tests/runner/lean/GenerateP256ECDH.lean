import Reference.P256ECDH

open Crypto.P256.ECDH
open EthLib.Cryptography.Secp256r1 (Fp Fn)

private def prime := Fp.modulus
open EthLib.Base.ByteOrder (toBE)

private def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def key (tag : UInt8) (x y : Nat) : Vector UInt8 65 :=
  #v[tag] ++ toBE 32 x ++ toBE 32 y

private def emit (tag : UInt8) (x y : Nat) (d : Nat := 1) : IO Unit := do
  let input := key tag x y
  let secret := toBE 32 d
  let (status, output) : UInt8 × Vector UInt8 32 := match reference input secret with
    | .invalidPeer => (5, Vector.replicate 32 0)
    | .invalidScalar => (4, Vector.replicate 32 0)
    | .shared bytes => (0, bytes)
  let row := input.toList ++ secret.toList ++ [status] ++ output.toList
  IO.println (String.intercalate " " (row.map (fun b => toString b.toNat)))

def main : IO Unit := do
  for i in [:256] do
    emit (UInt8.ofNat i) gx gy
  emit 4 gx (prime - gy)
  let edge := [0, 1, prime - 1, prime, prime + 1, 2^256 - 1]
  for x in gx :: edge do
    for y in gy :: edge do
      unless x == gx && y == gy do emit 4 x y
  for i in [:32] do
    emit 4 (gx ^^^ (2^(8*i))) gy
    emit 4 gx (gy ^^^ (2^(8*i)))

  for d in [0, 2, 3, 11, Fn.modulus - 2, Fn.modulus - 1, Fn.modulus, Fn.modulus + 1, 2^256 - 1] do
    emit 4 gx gy d
  emit 2 gx gy 0
  emit 4 prime gy Fn.modulus
