import Reference.BlsSwuG

open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsSwuG (referenceValue)

private def checkInput (a b : Nat) : IO Unit := do
  let (x, y) := referenceValue (a, b)
  IO.println (String.intercalate " " ([a, b, x, y].map toString))

def main : IO Unit := do
  let one := 2^384 % modulus
  let edge := [0, 1, modulus - 1, one, modulus - one, 2^320, 2^256 - 1, modulus / 2]
  for a in edge do
    for b in edge do checkInput a b
  let mut v := one
  for i in [:56] do
    v := (v * v + 240 + i) % modulus
    checkInput v ((v * (one + i) + 1012) % modulus)
