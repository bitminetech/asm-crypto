import Reference.BlsG1Double
import EthLib.Cryptography.Bls.Compress

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1Neg (Point)
open Crypto.BlsG1Double (decode)
open EthLib.Cryptography.Bls (G1)

def reference (point : Point) : Bool := G1.inSubgroup (decode point)

end Crypto.BlsG1InSubgroup
