import Reference.BlsG2Mul

open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsG2Mul (reference)

set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

private def g : G2 := G2.generator
example : Crypto.BlsG2Double.coordinates (reference 0 g) = Crypto.BlsG2Double.coordinates (G1.zero) := by decide +kernel
example : Crypto.BlsG2Double.coordinates (reference 1 g) = Crypto.BlsG2Double.coordinates (g) := by decide +kernel
example : Crypto.BlsG2Double.coordinates (reference 2 g) = Crypto.BlsG2Double.coordinates (G1.double g) := by decide +kernel
example : Crypto.BlsG2Double.coordinates (reference 3 g) = Crypto.BlsG2Double.coordinates (G1.add (G1.double g) g) := by decide +kernel
example : Crypto.BlsG2Double.coordinates (reference (2^256-1) G1.zero) = Crypto.BlsG2Double.coordinates (G1.zero) := by decide +kernel

#eval IO.println "BLS G2 scalar multiplication reference vectors passed"
