import Reference.BlsG1Affine
import EthLib.Cryptography.Bls.Compress

namespace Crypto.BlsG1Compress

open EthLib.Cryptography.Bls (G1)
open Crypto.BlsG1Neg (Point)

/-- The pinned EthLib compressed encoding of the native Jacobian coordinates. -/
def reference (p : Point) : Vector UInt8 48 :=
  G1.compress (Crypto.BlsG1Affine.decode p)

end Crypto.BlsG1Compress
