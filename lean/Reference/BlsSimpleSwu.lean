import Reference.BlsSwuG

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu

open Crypto.BlsFp6Mul (toFp2 fromFp2)
open EthLib.Cryptography.Bls (Fp2)

abbrev Value := Nat × Nat
abbrev Point := Value × Value

def coordinates (p : Fp2 × Fp2) : Point := (fromFp2 p.1, fromFp2 p.2)

/-- Canonical little-endian Montgomery coefficients at the private SWU entry. -/
def reference (u : Value) : Option Point :=
  (EthLib.Cryptography.Bls.HashToCurve.simpleSwu (toFp2 u)).toOption.map coordinates

def status (u : Value) : BitVec 64 := if (reference u).isSome then 0 else 10

end Crypto.BlsSimpleSwu
