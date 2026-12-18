import EthLib.Cryptography.Bls.HashToCurve
import Reference.SHA256

set_option autoImplicit false
namespace Crypto.BlsXmd

def reference := EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd

def maxLength : Nat := 8160

def required (message dst : Nat) := 4096 + message + dst

/-- The checked entry reports an invalid expansion length before it reads capacities. -/
def status (message dst length scratch uniform : Nat) : BitVec 64 :=
  if length > maxLength then 11 else
    if scratch < required message dst ∨ uniform < 24 + length then 1 else 0

def result (message dst : ByteArray) (length scratch uniform : Nat) : BitVec 64 × Option ByteArray :=
  let code := status message.size dst.size length scratch uniform
  (code,if code = 0 then (reference message dst length).toOption else none)

end Crypto.BlsXmd
