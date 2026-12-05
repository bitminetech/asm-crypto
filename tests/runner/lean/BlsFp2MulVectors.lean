import Reference.BlsFp2Mul

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (reference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 20000
set_option exponentiation.threshold 384

private def residue (n : Nat) : Nat := n * 2^384 % modulus

private def element (real imag : Nat) : Element :=
  ⟨toLE 48 (residue real), toLE 48 (residue imag)⟩

-- (2 + 3u)(4 + 5u) = -7 + 22u under u² = -1.
example : reference (element 2 3) (element 4 5) = (residue (modulus - 7), residue 22) := by decide +kernel
example : reference (element 0 1) (element 0 1) = (residue (modulus - 1), 0) := by decide +kernel
example : reference (element 0 0) (element (modulus - 1) (modulus - 1)) = (0, 0) := by decide +kernel
example : reference (element 1 0) (element (modulus - 1) 1) =
    (residue (modulus - 1), residue 1) := by decide +kernel
