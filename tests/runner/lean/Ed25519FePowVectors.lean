import Reference.Ed25519FePow

open Crypto.Ed25519.FePow (foldedRounds reference)
open Crypto.X25519.Invert (powerRounds)
open EthLib.Base.ByteOrder (ofLE toLE)

-- Expected residues use Python's three-argument pow with p = 2^255 - 19.
private def vectors : List (Nat × Nat × Nat) :=
  let p := 2 ^ 255 - 19
  [
   (0, 0, 0x1),
   (0, 1, 0x0),
   (1, 2 ^ 255 - 1, 0x1),
   (2, 17, 0x20000),
   (p - 1, 254, 0x1),
   (p - 1, 255, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec),
   (p, 2 ^ 254, 0x0),
   (2 ^ 256 - 1, 2 ^ 254 + 135, 0x17c7673706e15e1e2d1068962506d64e622058f2ccb9963a91904d124fd0cc3),
   (2 ^ 255 + 7, 2 ^ 255 - 1, 0x27a01c1b41623090ea80000),
   (19, p - 2, 0x2f286bca1af286bca1af286bca1af286bca1af286bca1af286bca1af286bca14)]

-- `rounds_match` relates this bounded modular evaluator to `reference`.
example : vectors.all (fun (input, exponent, expected) => powerRounds input 255 exponent == expected) = true := by
  decide +kernel

example : reference (toLE 32 2) (toLE 32 17) = 131072 := by
  decide +kernel

-- An exponent of one can preserve the noncanonical representative p.
example : ofLE (foldedRounds (toLE 32 Crypto.Ed25519.FeMul.rfcPrime) 1 1) =
    Crypto.Ed25519.FeMul.rfcPrime := by
  decide +kernel
