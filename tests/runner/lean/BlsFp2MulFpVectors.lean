import Reference.BlsFp2MulFp

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus FieldElement)
open Crypto.BlsFp2MulFp (reference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 20000
set_option exponentiation.threshold 384

private def residue (n : Nat) : Nat := n * 2^384 % modulus

private def scalar (n : Nat) : FieldElement := toLE 48 (residue n)

private def element (real imag : Nat) : Element := ⟨scalar real, scalar imag⟩

example : reference (element 3 5) (scalar 0) = (0, 0) := by decide +kernel
example : reference (element 3 5) (scalar 1) = (residue 3, residue 5) := by decide +kernel
example : reference (element 2 3) (scalar 4) = (residue 8, residue 12) := by decide +kernel
example : reference (element (modulus - 1) 1) (scalar (modulus - 1)) =
    (residue 1, residue (modulus - 1)) := by decide +kernel
