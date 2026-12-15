import Reference.BlsIsoMapG2

open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsIsoMapG2 (referenceValue)

private def checkInput (a b c d : Nat) : IO Unit := do
  let (x, y, z) := referenceValue (a, b) (c, d)
  IO.println (String.intercalate " " ([a, b, c, d, x.1, x.2, y.1, y.2, z.1, z.2].map toString))

def main : IO Unit := do
  let one := 2^384 % modulus
  let edge := [0, 1, modulus - 1, one, modulus - one, 2^320, 2^256 - 1, modulus / 2]
  for a in edge do
    for b in edge do checkInput a b b a
  -- x = -6 + 6u is a common root of the two denominator polynomials.
  let six := 6 * one % modulus
  for c in edge do checkInput (modulus - six) six c ((c + one) % modulus)
  let mut v := one
  for i in [:48] do
    v := (v * v + 240 + i) % modulus
    checkInput v ((v * (one + i) + 1012) % modulus) ((v + i) % modulus) ((v * i) % modulus)
