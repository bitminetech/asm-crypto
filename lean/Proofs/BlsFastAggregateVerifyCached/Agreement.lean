import Proofs.BlsFastAggregateVerifyCached.Index
import Proofs.BlsFastAggregateVerifyCached.Core
import Proofs.BlsFastAggregateVerifyCached.Decode
import Proofs.BlsFastAggregateVerifyCached.Subgroup

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1InSubgroup (isInfinity_false)
open Crypto.BlsG1Double (onCurve)
open Crypto.BlsG2Uncompress (Input)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

variable {keys : KeyTable} {count i : Nat} {tail : List Nat} {p : G1 Fp}

theorem checked_key (key : Vector UInt8 48) (q : G1 Fp) (dec : G1.uncompress key = .ok q)
    (nz : q.isInfinity = false) (sg : q.inSubgroup = true) :
    G1.keyValidatePoint key = .ok q := by
  rw [G1.keyValidatePoint,dec]
  simp only [bind,Except.bind,nz,sg,Bool.not_true,Bool.false_eq_true,if_false]
  rfl

theorem revalidate (hp : onCurve p) (sub : p.inSubgroup = true) (finite : p.z ≠ 0) :
    G1.keyValidatePoint (G1.compress p) = .ok (normalized p) := by
  have dec : G1.uncompress (G1.compress p) = .ok (normalized p) :=
    decode_sum p (isInfinity_false finite) (affine_equation hp finite)
  have sg := subgroup_same hp (normalized_curve hp finite) (normalized_same finite) sub
  have nz := isInfinity_false (p := normalized p) one_ne_zero
  exact checked_key _ _ dec nz sg

theorem compressed_infinity (inf : p.z = 0) :
    BlsKeyValidatePoint.reference (G1.compress p) = none := by
  have h : p.isInfinity = true := Fp.isZero_iff.mpr inf
  have b : G1.compress p = G1.infinityBytes := by
    unfold G1.compress
    simp only [h,if_true]
    rfl
  rw [b]
  rfl

theorem all_valid (ok : aggregate keys count G1.zero 0 (i :: tail) = some p)
    (msg : ByteArray) (sig : Input) :
    reference keys (i :: tail) count msg sig =
      if p.isInfinity then false else BlsCoreVerifyPoint.reference p msg sig := by
  rw [nonempty,ok]
  change BlsCoreVerify.reference (G1.compress p) msg sig = _
  by_cases inf : p.z = 0
  · have h : p.isInfinity = true := Fp.isZero_iff.mpr inf
    rw [h,if_pos rfl,BlsCoreVerify.invalid (compressed_infinity inf)]
  · obtain ⟨hp,sub⟩ := aggregate_subgroup _ (sum ok)
    rw [isInfinity_false inf,if_neg (by decide),BlsCoreVerify.reference,
      BlsCoreVerifyPoint.core _ (revalidate hp sub inf),normalized_verification inf]

theorem failed (bad : aggregate keys count G1.zero 0 (i :: tail) = none)
    (msg : ByteArray) (sig : Input) : reference keys (i :: tail) count msg sig = false := by
  rw [nonempty,bad]

#print axioms checked_key
#print axioms revalidate
#print axioms compressed_infinity
#print axioms all_valid
#print axioms failed

end Crypto.BlsFastAggregateVerifyCached
