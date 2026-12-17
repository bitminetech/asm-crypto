import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.Fk20

open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup computeCellsAndKzgProofsPolynomialcoeff)

/-- FK20 consumes exactly 4096 Montgomery coefficients, decoded in degree order. -/
def reference (setup : TrustedSetup) (x : Vector Fr 4096) :=
  computeCellsAndKzgProofsPolynomialcoeff setup x.toArray

end Crypto.Kzg.Fk20
