import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.ComputeKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGProof computeKzgProof)

def required : Nat := 2097152

/-- Capacity is checked before the polynomial encodings are read. -/
def reference (size : Nat) (settings : TrustedSetup) (blob : Blob) (z : Vector UInt8 32) :
    BitVec 64 × Option (KZGProof × Vector UInt8 32) :=
  if size < required then (1, none)
  else match computeKzgProof settings blob z with
    | .ok c => (0, some c)
    | .error _ => (10, none)

end Crypto.Kzg.ComputeKzgProof
