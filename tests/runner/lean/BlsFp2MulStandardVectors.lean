import Reference.BlsFp2MulStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2MulStandard (ethlibReference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 20000
set_option exponentiation.threshold 384

private def residue (n : Nat) : Nat := n * 2^384 % modulus

private def element (real imag : Nat) : Element :=
  ⟨toLE 48 (residue real), toLE 48 (residue imag)⟩

example : ethlibReference (element 0 0) (element 2 3) = (0, 0) := by decide +kernel
example : ethlibReference (element 0 1) (element 0 1) = (residue (modulus - 1), 0) := by decide +kernel
example : ethlibReference (element 2 3) (element 2 3) = (residue (modulus - 5), residue 12) := by decide +kernel
example : ethlibReference (element (modulus - 1) 1) (element (modulus - 1) 1) = (0, residue (modulus - 2)) := by decide +kernel

example : ethlibReference (element 2 3) (element 5 7) = (residue (modulus - 11), residue 29) := by decide +kernel
