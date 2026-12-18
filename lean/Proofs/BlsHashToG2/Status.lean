import Proofs.BlsHashToG2.Affine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

namespace Crypto.BlsHashToG2

open EthLib.Cryptography.Bls (G1 G2 BlsError)
open EthLib.Exports (Result toResult)

variable {msg dst : ByteArray} {capacity : Nat}

theorem insufficient (small : capacity < required msg dst) : status msg dst capacity = 1#64 := by
  rw [status, if_pos small]
  rfl

theorem sufficient (fits : required msg dst ≤ capacity) : status msg dst capacity ≠ 1#64 := by
  rw [status, if_neg (Nat.not_lt.mpr fits)]
  cases BlsHashToG2Point.reference msg dst with
  | error => exact (by decide : (10#64) ≠ 1#64)
  | ok p =>
    change (if p.isInfinity then 12#64 else 0#64) ≠ 1#64
    split <;> decide

theorem export_ok {p : G2} (h : BlsHashToG2Point.reference msg dst = .ok p) :
    reference msg dst =
      if p.isInfinity then toResult (ε := BlsError) none (.error .pointAtInfinity)
      else .ok (encode p.toAffine) := by
  unfold reference EthLib.Cryptography.Bls.Exports.hashToG2Export
  change (do
    let q ← toResult none (BlsHashToG2Point.reference msg dst)
    if q.isInfinity then toResult (ε := BlsError) none (.error .pointAtInfinity)
    return encode q.toAffine) = _
  rw [h]
  by_cases b : p.isInfinity = true
  · rw [if_pos b]
    simp only [toResult,Except.mapError,bind,Except.bind,pure,Except.pure,if_pos b]
  · rw [if_neg b]
    simp only [toResult,Except.mapError,bind,Except.bind,pure,Except.pure,if_neg b]

theorem export_failure {err : BlsError} (h : BlsHashToG2Point.reference msg dst = .error err) :
    reference msg dst = toResult none (.error err) := by
  unfold reference EthLib.Cryptography.Bls.Exports.hashToG2Export
  unfold BlsHashToG2Point.reference at h
  rw [h]
  rfl

theorem failed {err : BlsError} (fits : required msg dst ≤ capacity)
    (h : BlsHashToG2Point.reference msg dst = .error err) :
    status msg dst capacity = 10#64 := by
  rw [status,if_neg (Nat.not_lt.mpr fits),h]
  rfl

theorem completed {p : G2} (fits : required msg dst ≤ capacity)
    (h : BlsHashToG2Point.reference msg dst = .ok p) :
    status msg dst capacity = if p.isInfinity then 12#64 else 0#64 := by
  rw [status,if_neg (Nat.not_lt.mpr fits),h]
  rfl

theorem affine_bytes {p : BlsG2Neg.Point}
    (fits : required msg dst ≤ capacity)
    (rep : BlsHashToG2Point.represents msg dst (BlsG2Double.decode p)) :
    status msg dst capacity = (if (BlsG2Double.decode p).isInfinity then 12#64 else 0#64) ∧
    ((BlsG2Double.decode p).isInfinity = false →
      reference msg dst = .ok (encode (BlsFp6Mul.toFp2 (BlsG2Affine.reference p).1,
        BlsFp6Mul.toFp2 (BlsG2Affine.reference p).2))) := by
  obtain ⟨q,ok,eq⟩ := rep
  obtain ⟨inf,xy⟩ := affine p q eq
  refine ⟨by rw [completed fits ok,inf],?_⟩
  intro finite
  rw [export_ok ok,xy,← inf,finite]
  rfl

#print axioms insufficient
#print axioms sufficient
#print axioms export_ok
#print axioms export_failure
#print axioms failed
#print axioms completed
#print axioms affine_bytes

end Crypto.BlsHashToG2
