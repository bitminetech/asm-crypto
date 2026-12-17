import EthLib.Cryptography.Kzg.Fft

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open EthLib.Cryptography.Bls (Fr)

abbrev Point := EthLib.Cryptography.Bls.G1

/-- The order of both arrays is the transform size. Points are compared projectively. -/
def reference (values : Array Point) (roots : Array Fr) : Array Point :=
  EthLib.Cryptography.Kzg.fftG1 values roots

end Crypto.Kzg.G1Fft
