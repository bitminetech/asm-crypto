import Reference.BlsCoreVerifyPoint
import Proofs.BlsG2Uncompress.Representation
import Proofs.BlsG1Neg.EthLibBridge
import Proofs.BlsHashToG2.Affine

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerifyPoint

open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 pairingCheck pairFactor)
open EthLib.Cryptography.Bls.Signatures (DST signatureSubgroupCheck)
open Crypto.BlsG2Uncompress (Input)

open EthLib.Base (exactArray? exactBytes? packBytes)
open Crypto.BlsG1Affine (decode)
open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE toLE)

variable {key : G1 Fp} {msg : ByteArray} {sig : Input} {r q : G2}

theorem exact_width {n : Nat} (v : Vector UInt8 n) : exactBytes? n (packBytes v) = some v := by
  unfold exactBytes? exactArray? packBytes
  rw [dif_pos v.size_toArray]

theorem same_cases (x : Except EthLib.Cryptography.Bls.BlsError G2)
    (bad : EthLib.Cryptography.Bls.BlsError → Bool) (ok : G2 → Bool) :
    EthLib.Cryptography.Bls.Signatures.coreVerify.match_1 (fun _ => Bool) x bad ok =
      reference.match_1 (fun _ => Bool) x bad ok := by
  cases x <;> rfl

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.Signatures (coreVerify)

/-- Lift the two width checks and prior validation through the pinned parser.
    The expensive pairing predicate remains abstract throughout this step. -/
theorem specialize (pk : Vector UInt8 48) (k : Option (Vector UInt8 48)) (s : Option Input)
    (parse : Input → Except BlsError G2) (validate : Vector UInt8 48 → Except BlsError (G1 Fp))
    (hash : Except BlsError G2) (test : Array (G1 Fp × G2) → Bool)
    (hk : k = some pk) (hs : s = some sig) (h : validate pk = .ok key) :
    coreVerify.match_7 (fun _ => Bool) s (fun _ => false) (fun b =>
      coreVerify.match_1 (fun _ => Bool) (parse b) (fun _ => false) (fun r =>
        signatureSubgroupCheck r &&
          coreVerify.match_5 (fun _ => Bool) k (fun _ => false) (fun bytes =>
            coreVerify.match_3 (fun _ => Bool) (validate bytes) (fun _ => false) (fun p =>
              coreVerify.match_1 (fun _ => Bool) hash (fun _ => false) (fun q => test #[(G1.generator,r),(G1.neg p,q)]))))) =
    reference.match_1 (fun _ => Bool) (parse sig) (fun _ => false) (fun r =>
      signatureSubgroupCheck r &&
        reference.match_1 (fun _ => Bool) hash (fun _ => false) (fun q => test #[(G1.generator,r),(G1.neg key,q)])) := by
  subst k s
  simp only [h,same_cases]

theorem core (pk : Vector UInt8 48) (h : G1.keyValidatePoint pk = .ok key) :
    coreVerify (packBytes pk) msg (packBytes sig) DST = reference key msg sig := by
  delta coreVerify reference
  exact specialize pk _ _ G2.uncompress G1.keyValidatePoint
    (EthLib.Cryptography.Bls.HashToCurve.hashToG2 msg DST) pairingCheck
    (exact_width pk) (exact_width sig) h

theorem rejected (bad : BlsG2Uncompress.reference sig = none) :
    verdict key msg sig = 0 := by
  unfold BlsG2Uncompress.reference at bad
  unfold verdict reference
  cases e : G2.uncompress sig with
  | error => rfl
  | ok p => rw [e] at bad; contradiction

theorem parsed {p : BlsG2Neg.Point} (ok : BlsG2Uncompress.reference sig = some p) :
    G2.uncompress sig = .ok (BlsG2Double.decode p) := by
  unfold BlsG2Uncompress.reference at ok
  cases e : G2.uncompress sig with
  | error => rw [e] at ok; contradiction
  | ok a =>
    rw [e] at ok
    change some (BlsG2Uncompress.encodePoint a) = some p at ok
    rw [← Option.some.inj ok,BlsG2Uncompress.decode_encode]

theorem outside (ok : G2.uncompress sig = .ok r) (bad : G2.inSubgroup r = false) :
    verdict key msg sig = 0 := by
  unfold verdict reference
  rw [ok]
  simp only [signatureSubgroupCheck,bad,Bool.false_and,Bool.false_eq_true,↓reduceIte]

theorem hash_failure {err : EthLib.Cryptography.Bls.BlsError} (ok : G2.uncompress sig = .ok r)
    (bad : BlsHashToG2Point.reference msg DST = .error err) :
    verdict key msg sig = 0 := by
  unfold BlsHashToG2Point.reference at bad
  simp only [verdict,reference,ok,bad,Bool.and_false,Bool.false_eq_true,↓reduceIte]

def encode (p : G1 Fp) : BlsG1Neg.Point :=
  ⟨toLE 48 (fromFp p.x),toLE 48 (fromFp p.y),toLE 48 (fromFp p.z)⟩

theorem decode_encode (p : G1 Fp) : decode (encode p) = p := by
  simp only [decode,encode,BlsG2Uncompress.field_value,BlsFp2Sqrt.roundtrip]

theorem negated {a b : BlsG1Neg.Point} (valid : BlsG1Neg.Valid a) (h : BlsG1Neg.Result a b) :
    decode b = G1.neg (decode a) := by
  have eq := BlsG1Neg.result_ethlib valid h
  have coords := congrArg (fun t : Nat × Nat × Nat =>
    (⟨toFp t.1,toFp t.2.1,toFp t.2.2⟩ : G1 Fp)) eq
  simp only [BlsG1Double.coordinates,BlsFp2Sqrt.roundtrip] at coords
  exact coords

theorem pair_scaled (k : G1 Fp) (h : G1.projectiveEq q r = true) :
    pairFactor (k,q) = pairFactor (k,r) := by
  obtain ⟨inf,aff⟩ := BlsHashToG2.projected q r h
  simp only [pairFactor,inf,aff]

theorem two_factors (a : G1 Fp × G2) (b c : G1 Fp × G2) (h : pairFactor b = pairFactor c) :
    pairingCheck #[a,b] = pairingCheck #[a,c] := by
  simp only [pairingCheck,List.filterMap_toArray,List.filterMap_cons,h]

def pairs (r : BlsG2Neg.Point) (neg : BlsG1Neg.Point) (q : BlsG2Neg.Point) : List Pair :=
  [⟨encode G1.generator,r⟩,⟨neg,q⟩]

theorem accepted {a b : BlsG1Neg.Point} {p t : BlsG2Neg.Point}
    (valid : BlsG1Neg.Valid a) (neg : BlsG1Neg.Result a b)
    (ok : BlsG2Uncompress.reference sig = some p) (member : G2.inSubgroup (BlsG2Double.decode p) = true)
    (hash : BlsHashToG2Point.represents msg DST (BlsG2Double.decode t)) :
    BlsPairingCheck.reference (pairs p b t) = reference (decode a) msg sig := by
  obtain ⟨u,eq,projected⟩ := hash
  unfold BlsHashToG2Point.reference at eq
  simp only [reference,parsed ok,signatureSubgroupCheck,member,Bool.true_and,eq,
    BlsPairingCheck.reference,pairs,List.map_cons,List.map_nil,Pair.decode,decode_encode,negated valid neg]
  exact two_factors (G1.generator,BlsG2Double.decode p) (G1.neg (decode a),BlsG2Double.decode t)
    (G1.neg (decode a),u) (pair_scaled _ projected)

#print axioms exact_width
#print axioms same_cases
#print axioms specialize
#print axioms core
#print axioms rejected
#print axioms parsed
#print axioms outside
#print axioms hash_failure
#print axioms decode_encode
#print axioms negated
#print axioms pair_scaled
#print axioms two_factors
#print axioms accepted

end Crypto.BlsCoreVerifyPoint
