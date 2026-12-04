import Reference.X25519AddField

open Crypto.X25519.Add
open EthLib.Base.ByteOrder (toLE)

example : sumReference (toLE 32 0) (toLE 32 0) = 0 := by decide +kernel
example : sumReference (toLE 32 (modulus - 1)) (toLE 32 1) = 0 := by decide +kernel
example : sumReference (toLE 32 (wordBound - 1)) (toLE 32 (wordBound - 1)) = 74 := by
  decide +kernel
example : foldCarry (foldCarry (2 * (wordBound - 1))) = 74 := by decide +kernel
