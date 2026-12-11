import Reference.X25519SubStandard

open Crypto.Reference.Curve25519Sub (modulus wordBound)
open Crypto.X25519.Sub.Standard
open EthLib.Base.ByteOrder (toLE)

example : reference (toLE 32 0) (toLE 32 0) = toLE 32 0 := by decide +kernel
example : reference (toLE 32 0) (toLE 32 (wordBound - 38)) =
    toLE 32 0 := by decide +kernel
example : reference (toLE 32 0) (toLE 32 (wordBound - 37)) =
    toLE 32 (wordBound - 39) := by decide +kernel
example : reference (toLE 32 0) (toLE 32 (wordBound - 1)) =
    toLE 32 (wordBound - 75) := by decide +kernel
example : (fieldValue (reference (toLE 32 0) (toLE 32 (wordBound - 1)))).val =
    modulus - 37 := by decide +kernel
