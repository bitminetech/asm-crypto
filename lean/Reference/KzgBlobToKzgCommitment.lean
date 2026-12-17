import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.BlobToKzgCommitment

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGCommitment blobToKzgCommitment)

def required : Nat := 2097152

/-- Capacity is checked before the polynomial encodings are read. -/
def reference (size : Nat) (settings : TrustedSetup) (blob : Blob) :
    BitVec 64 × Option KZGCommitment :=
  if size < required then (1, none)
  else match blobToKzgCommitment settings blob with
    | .ok c => (0, some c)
    | .error _ => (10, none)

end Crypto.Kzg.BlobToKzgCommitment
