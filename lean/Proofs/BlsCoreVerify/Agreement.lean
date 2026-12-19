import Reference.BlsCoreVerify
import Proofs.BlsCoreVerifyPoint.Agreement
import Proofs.BlsKeyValidatePoint.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace Crypto.BlsCoreVerify

open EthLib.Cryptography.Bls (Fp G1 G2 BlsError pairingCheck)
open EthLib.Cryptography.Bls.Signatures (DST coreVerify signatureSubgroupCheck)
open Crypto.BlsG2Uncompress (Input)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Affine (decode)
open Crypto.BlsCoreVerifyPoint (exact_width)

variable {pk : FieldElement} {sig : Input} {msg : ByteArray} {a : BlsG1Neg.Point}

private theorem invalid_key (k : Option FieldElement) (s : Option Input)
    (parse : Input → Except BlsError G2) (validate : FieldElement → Except BlsError (G1 Fp))
    (hash : Except BlsError G2) (test : Array (G1 Fp × G2) → Bool)
    (hk : k = some pk) (hs : s = some sig) {err : BlsError} (h : validate pk = .error err) :
    coreVerify.match_7 (fun _ => Bool) s (fun _ => false) (fun b =>
      coreVerify.match_1 (fun _ => Bool) (parse b) (fun _ => false) (fun r =>
        signatureSubgroupCheck r &&
          coreVerify.match_5 (fun _ => Bool) k (fun _ => false) (fun bytes =>
            coreVerify.match_3 (fun _ => Bool) (validate bytes) (fun _ => false) (fun p =>
              coreVerify.match_1 (fun _ => Bool) hash (fun _ => false) (fun q => test #[(G1.generator,r),(G1.neg p,q)]))))) =
      false := by
  subst k s
  cases e : parse sig <;> simp only [e,h,Bool.and_false]

theorem invalid (bad : BlsKeyValidatePoint.reference pk = none) :
    reference pk msg sig = false := by
  unfold BlsKeyValidatePoint.reference at bad
  cases e : G1.keyValidatePoint pk with
  | ok p => rw [e] at bad; contradiction
  | error err =>
    delta reference coreVerify
    exact invalid_key _ _ G2.uncompress G1.keyValidatePoint
      (EthLib.Cryptography.Bls.HashToCurve.hashToG2 msg DST) pairingCheck
      (exact_width pk) (exact_width sig) e

theorem validated (ok : BlsKeyValidatePoint.reference pk = some a) :
    BlsG1Neg.Valid a ∧ G1.keyValidatePoint pk = .ok (decode a) := by
  unfold BlsKeyValidatePoint.reference at ok
  cases e : G1.keyValidatePoint pk with
  | error err => rw [e] at ok; contradiction
  | ok p =>
    rw [e] at ok
    change some (BlsG1Uncompress.encodePoint p) = some a at ok
    have decoded : decode (BlsG1Uncompress.encodePoint p) = p := BlsG1Decode.decode_encode p
    rw [← Option.some.inj ok,decoded]
    exact ⟨BlsG1Decode.canonical p,rfl⟩

def keyPoint (a : FieldElement) : BlsG1Neg.Point :=
  (BlsKeyValidatePoint.reference a).getD ⟨a,a,a⟩

def Validated (a : FieldElement) := BlsKeyValidatePoint.reference a = some (keyPoint a)

theorem Validated.valid (v : Validated pk) : BlsG1Neg.Valid (keyPoint pk) := (validated v).1

theorem key_status (h : BlsKeyValidatePoint.status pk = 0) : Validated pk := by
  unfold BlsKeyValidatePoint.status at h
  unfold Validated keyPoint
  cases e : BlsKeyValidatePoint.reference pk with
  | none => rw [e] at h; contradiction
  | some => rfl

theorem key_rejected (h : BlsKeyValidatePoint.status pk ≠ 0) : verdict pk msg sig = 0 := by
  unfold BlsKeyValidatePoint.status at h
  cases e : BlsKeyValidatePoint.reference pk with
  | none => simp only [verdict,invalid e,Bool.false_eq_true,↓reduceIte]
  | some => rw [e] at h; exact False.elim (h rfl)

theorem accepted (ok : BlsKeyValidatePoint.reference pk = some a) :
    reference pk msg sig = BlsCoreVerifyPoint.reference (decode a) msg sig :=
  BlsCoreVerifyPoint.core pk (validated ok).2

theorem specialize (f : ∀ p, BlsCoreVerifyPoint.verdict p msg sig = 0) :
    verdict pk msg sig = 0 := by
  cases h : BlsKeyValidatePoint.reference pk with
  | none => simp only [verdict,invalid h,Bool.false_eq_true,↓reduceIte]
  | some p => rw [verdict,accepted h]; exact f _

theorem rejected (bad : BlsG2Uncompress.reference sig = none) :
    verdict pk msg sig = 0 :=
  specialize (fun _ => BlsCoreVerifyPoint.rejected bad)

theorem outside {r : G2} (ok : G2.uncompress sig = .ok r) (bad : G2.inSubgroup r = false) :
    verdict pk msg sig = 0 :=
  specialize (fun _ => BlsCoreVerifyPoint.outside ok bad)

theorem hash_failure {r : G2} {err : BlsError} (ok : G2.uncompress sig = .ok r)
    (bad : BlsHashToG2Point.reference msg DST = .error err) :
    verdict pk msg sig = 0 :=
  specialize (fun _ => BlsCoreVerifyPoint.hash_failure ok bad)

#print axioms invalid
#print axioms validated
#print axioms Validated.valid
#print axioms key_status
#print axioms key_rejected
#print axioms accepted
#print axioms specialize
#print axioms rejected
#print axioms outside
#print axioms hash_failure

end Crypto.BlsCoreVerify
