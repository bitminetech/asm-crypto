import Reference.X25519MulStandard

open Crypto.X25519.Add (modulus wordBound)
open Crypto.X25519.Mul.Standard (reference)
open EthLib.Base.ByteOrder (toLE)

example : (reference (toLE 32 0) (toLE 32 (wordBound - 1))).val = 0 := by decide +kernel
example : (reference (toLE 32 7) (toLE 32 13)).val = 91 := by decide +kernel
example : (reference (toLE 32 (modulus - 1)) (toLE 32 (modulus - 2))).val = 2 := by decide +kernel
example : (reference (toLE 32 (wordBound - 1)) (toLE 32 (wordBound - 1))).val = 1369 := by decide +kernel
