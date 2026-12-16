import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.ComputeChallenge
open EthLib.Cryptography.Kzg (Blob Bytes48 blobToPolynomial bytesToKzgCommitment
  computeChallenge blsFieldToBytes)

def required : Nat := 2097152

/-- Fixed-size inputs to EthLib's challenge export. Check workspace before either validation. -/
def reference (capacity : Nat) (blob : Blob) (bytes : Bytes48) : BitVec 64 × Option (Vector UInt8 32) :=
  if capacity < required then (1, none)
  else match blobToPolynomial blob with
    | .error _ => (10, none)
    | .ok _ =>
      match bytesToKzgCommitment bytes with
      | .error _ => (13, none)
      | .ok c => (0, some (blsFieldToBytes (computeChallenge blob c)))

end Crypto.Kzg.ComputeChallenge
