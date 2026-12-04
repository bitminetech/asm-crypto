import Reference.Ed25519FeMul

open Crypto.X25519.Add (modulus wordBound)
open Crypto.X25519.Mul (productReference reduceProduct)
open EthLib.Base.ByteOrder (toLE)

example : productReference (toLE 32 0) (toLE 32 (wordBound - 1)) = 0 := by decide +kernel
example : productReference (toLE 32 7) (toLE 32 13) = 91 := by decide +kernel
example : productReference (toLE 32 (modulus - 1)) (toLE 32 (modulus - 2)) = 2 := by decide +kernel
example : Crypto.Ed25519.FeMul.productReference
    (toLE 32 (wordBound - 1)) (toLE 32 (wordBound - 1)) = 1369 := by decide +kernel
example : reduceProduct ((wordBound - 1) * (wordBound - 1)) % modulus = 1369 := by decide +kernel
