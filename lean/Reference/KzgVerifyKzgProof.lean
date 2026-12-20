import Reference.KzgVerifyImpl
import Reference.KzgValidateG1
import Reference.KzgFrFromBytes

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup KzgError verifyKzgProof validateKzgG1Point bytesToBlsField)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.Kzg.FrSub (ScalarBytes)

/-- Public values, including the declared and independently accessible scratch extent. -/
structure Input where
  setup : TrustedSetup
  commitment : FieldElement
  z : ScalarBytes
  y : ScalarBytes
  proof : FieldElement
  capacity : Nat

def required : Nat := 2097152

def reference (v : Input) : Except KzgError Bool :=
  verifyKzgProof v.setup v.commitment v.z v.y v.proof

def code : Except KzgError Bool → BitVec 64
  | .ok _ => 0
  | .error (.invalidCommitment _) => 13
  | .error (.invalidProof _) => 14
  | .error _ => 10

def status (v : Input) : BitVec 64 :=
  if v.capacity < required then 1 else code (reference v)

def check (v : Input) (c : G1 Fp) (z y : Fr) (p : G1 Fp) : VerifyImpl.Input :=
  ⟨v.setup.g2Monomial[1]'(by decide),c,p,z,y⟩

theorem short (v : Input) (h : v.capacity < required) : status v = 1 :=
  if_pos h

theorem sufficient (v : Input) (h : required ≤ v.capacity) : status v ≠ 1 := by
  rw [status,if_neg (Nat.not_lt.mpr h)]
  cases reference v with
  | ok => simp [code]
  | error e => cases e <;> simp [code]

#print axioms short
#print axioms sufficient

end Crypto.Kzg.VerifyKzgProof
