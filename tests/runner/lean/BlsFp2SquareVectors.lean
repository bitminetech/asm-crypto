import Reference.BlsFp2Square

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Square (reference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 20000
set_option exponentiation.threshold 384

private def residue (n : Nat) : Nat := n * 2^384 % modulus

private def element (real imag : Nat) : Element :=
  ⟨toLE 48 (residue real), toLE 48 (residue imag)⟩

example : reference (element 0 0) = (0, 0) := by decide +kernel
example : reference (element 0 1) = (residue (modulus - 1), 0) := by decide +kernel
example : reference (element 2 3) = (residue (modulus - 5), residue 12) := by decide +kernel
example : reference (element (modulus - 1) 1) = (0, residue (modulus - 2)) := by decide +kernel
