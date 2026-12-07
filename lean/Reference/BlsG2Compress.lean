import Reference.BlsG2Affine
import EthLib.Cryptography.Bls.Compress

namespace Crypto.BlsG2Compress

open Crypto.BlsG2Neg (Point)
open EthLib.Cryptography.Bls (G2)

/-- The pinned EthLib compression of the point stored in native Montgomery coordinates. -/
def reference (p : Point) : Vector UInt8 96 := G2.compress (Crypto.BlsG2Affine.decode p)

end Crypto.BlsG2Compress
