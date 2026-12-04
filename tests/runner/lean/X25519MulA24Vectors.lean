import Reference.X25519MulA24

open Crypto.X25519.MulA24
open Crypto.X25519.Add (modulus wordBound foldCarry)
open EthLib.Base.ByteOrder (toLE)

example : scaledReference (toLE 32 0) = 0 := by decide +kernel
example : scaledReference (toLE 32 1) = 121665 := by decide +kernel
example : scaledReference (toLE 32 (modulus - 1)) = modulus - 121665 := by decide +kernel
example : scaledReference (toLE 32 (wordBound - 1)) = 4501605 := by decide +kernel
example : foldCarry (foldCarry ((wordBound - 1) * 121665)) = 4501605 := by decide +kernel
