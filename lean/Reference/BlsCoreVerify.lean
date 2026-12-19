import Reference.BlsCoreVerifyPoint
import Reference.BlsKeyValidatePoint

namespace Crypto.BlsCoreVerify

open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (DST coreVerify)
open Crypto.BlsG2Uncompress (Input)
open Crypto.BlsFpNeg (FieldElement)

/-- Fixed-width key and signature, with the BLS signature domain from EthLib. -/
def reference (pk : FieldElement) (msg : ByteArray) (sig : Input) : Bool :=
  coreVerify (packBytes pk) msg (packBytes sig) DST

def verdict (pk : FieldElement) (msg : ByteArray) (sig : Input) : BitVec 64 :=
  if reference pk msg sig then 1 else 0

end Crypto.BlsCoreVerify
