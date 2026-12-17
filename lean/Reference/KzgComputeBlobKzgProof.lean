import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGProof computeBlobKzgProof)

def required : Nat := 2097152

/-- Capacity is checked before the polynomial encodings are read. -/
def reference (size : Nat) (settings : TrustedSetup) (blob : Blob) (commitment : Vector UInt8 48) :
    BitVec 64 × Option KZGProof :=
  if size < required then (1, none)
  else match computeBlobKzgProof settings blob commitment with
    | .ok c => (0, some c)
    | .error (.invalidCommitment _) => (13, none)
    | .error _ => (10, none)

end Crypto.Kzg.ComputeBlobKzgProof
