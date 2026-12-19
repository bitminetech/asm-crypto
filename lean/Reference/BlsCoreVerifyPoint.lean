import Reference.BlsPairingCheck
import Reference.BlsG2Uncompress
import Reference.BlsG2InSubgroup
import Reference.BlsHashToG2Point
import EthLib.Cryptography.Bls.Signatures

set_option autoImplicit false

namespace Crypto.BlsCoreVerifyPoint
open EthLib.Cryptography.Bls (Fp G1 G2 pairingCheck)
open EthLib.Cryptography.Bls.Signatures (DST signatureSubgroupCheck)
open Crypto.BlsG2Uncompress (Input)

/-- EthLib core verification with a prevalidated key and a fixed-width signature. -/
def reference (key : G1 Fp) (msg : ByteArray) (sig : Input) : Bool :=
  match G2.uncompress sig with
  | .error _ => false
  | .ok r =>
    signatureSubgroupCheck r &&
    match EthLib.Cryptography.Bls.HashToCurve.hashToG2 msg DST with
    | .error _ => false
    | .ok q => pairingCheck #[(G1.generator, r), (G1.neg key, q)]

def verdict (key : G1 Fp) (msg : ByteArray) (sig : Input) : BitVec 64 :=
  if reference key msg sig then 1 else 0

end Crypto.BlsCoreVerifyPoint
