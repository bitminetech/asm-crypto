import Reference.Curve25519Sub

open Crypto.Reference.Curve25519Sub
open EthLib.Base.ByteOrder (toLE)

example : differenceReference (toLE 32 0) (toLE 32 0) = 0 := by decide +kernel
example : differenceReference (toLE 32 (modulus - 1)) (toLE 32 1) = modulus - 2 := by decide +kernel
example : differenceReference (toLE 32 0) (toLE 32 1) = modulus - 1 := by decide +kernel
example : differenceReference (toLE 32 0) (toLE 32 (wordBound - 1)) = modulus - 37 := by decide +kernel
example : foldedDifference 0 (wordBound - 38) = 0 := by decide +kernel
example : foldedDifference 0 (wordBound - 37) = wordBound - 39 := by decide +kernel
example : foldedDifference 0 (wordBound - 39) = 1 := by decide +kernel
example : foldedDifference 0 (wordBound - 1) = wordBound - 75 := by decide +kernel
