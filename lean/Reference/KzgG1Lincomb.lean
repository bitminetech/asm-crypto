import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

abbrev Point := G1 Fp

/-- A size word, converted scalars, 256 point slots including the temporary
    result of each addition, and two running sums. -/
def required (n : Nat) := 8 + 32*n + 258*144

/-- Both arrays have the length specified by the input count. -/
def reference (size : Nat) (points : Array Point) (scalars : Array Fr) :
    BitVec 64 × Option Point :=
  if size < required points.size then (1,none)
  else match g1LincombPoints points scalars with
       | .ok p => (0,some p)
       | .error _ => (2,none)

end Crypto.Kzg.G1Lincomb
