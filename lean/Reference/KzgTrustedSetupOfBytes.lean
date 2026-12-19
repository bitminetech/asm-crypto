import EthLib.Cryptography.Kzg.TrustedSetup

set_option autoImplicit false
namespace Crypto.Kzg.TrustedSetupOfBytes

open EthLib.Cryptography.Kzg (KzgError TrustedSetup)

structure Input where
  lagrange : ByteArray
  monomial : ByteArray
  second : ByteArray

def Sized (v : Input) : Prop :=
  v.lagrange.size = 196608 ∧ v.monomial.size = 196608 ∧ v.second.size = 6240

instance (v : Input) : Decidable (Sized v) := by unfold Sized; infer_instance

/-- Consecutive compressed points. The count check precedes all reads. -/
def block (width : Nat) (b : ByteArray) (i : Nat) : Vector UInt8 width :=
  Vector.ofFn fun j => b.data[i * width + j.val]?.getD 0

def blocks (n width : Nat) (b : ByteArray) : Array ByteArray :=
  Array.ofFn fun i : Fin n => ByteArray.mk (block width b i.val).toArray

def reference (v : Input) : Except KzgError TrustedSetup :=
  if Sized v then
    TrustedSetup.ofBytes (blocks 4096 48 v.lagrange) (blocks 4096 48 v.monomial) (blocks 65 96 v.second)
  else .error .invalidTrustedSetup

def status (v : Input) : BitVec 64 := match reference v with
  | .ok _ => 0
  | .error _ => 21

end Crypto.Kzg.TrustedSetupOfBytes
