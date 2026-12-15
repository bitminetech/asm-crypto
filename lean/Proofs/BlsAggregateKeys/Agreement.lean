import Proofs.BlsG1Decode.Reference
import Proofs.BlsG1Add.Curve
import Reference.BlsAggregateKeys
import Reference.BlsG1AddAffine
import EthLib.Cryptography.Bls.Signatures

namespace Crypto.BlsAggregateKeys

open EthLib.Cryptography.Bls (BLSPubkey BlsError Fp G1)
open EthLib.Cryptography.Bls.Signatures (aggregatePubkeyPoint addPubkeyPoint ethAggregatePubkeys)
open Crypto.BlsG1Uncompress (encodePoint)

def loop (acc : G1 Fp) (i : Nat) : Keys → Sum
  | [] => .ok acc
  | k :: ks =>
    match G1.keyValidatePoint k with
    | .error _ => .error (.invalidPubkey (some i))
    | .ok p => loop (G1.add acc p) (i+1) ks

theorem fold_loop (keys : Keys) (i : Nat) (acc : G1 Fp) :
    (keys.zipIdx i).foldlM addPubkeyPoint acc = loop acc i keys := by
  induction keys generalizing i acc with
  | nil => rfl
  | cons k ks ih =>
    rw [List.zipIdx_cons,List.foldlM_cons,loop]
    unfold addPubkeyPoint
    dsimp only
    cases h : G1.keyValidatePoint k with
    | error => rfl
    | ok p => exact ih (i+1) (G1.add acc p)

theorem reference_nil : reference [] = .error .emptyPubkeyList := rfl

theorem reference_cons (k : BLSPubkey) (ks : Keys) :
    reference (k::ks) = loop G1.zero 0 (k::ks) := by
  unfold reference aggregatePubkeyPoint
  simp only [List.isEmpty_toArray,List.isEmpty_cons,Bool.false_eq_true,if_false]
  rw [← Array.foldlM_toList,Array.toList_zipIdx,List.toList_toArray]
  exact fold_loop _ _ _

open Crypto.BlsG1Uncompress (spec_encoding_eq parsedSpec specEncoding finiteSpec parseThen specTail rootSpec)
open Crypto.BlsG1Double (onCurve decode coordinates)
open Crypto.BlsG1Decode (decode_encode canonical uncompress_onCurve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem root_z (x : Fp) (sign : Prop) [Decidable sign] (raw : Except BlsError Fp)
    (p : G1 Fp) (h : rootSpec x sign raw = .ok p) : p.z = Fp.one := by
  cases raw with
  | error => cases h
  | ok y =>
    have eq : (⟨x, if (y.signBit = true) = sign then y else -y, Fp.one⟩ : G1 Fp) = p := Except.ok.inj h
    rw [← eq]

theorem parse_z (raw : Except BlsError Fp) (tail : Fp → Except BlsError (G1 Fp))
    (hz : ∀ x p, tail x = .ok p → p.z = Fp.one) (p : G1 Fp)
    (h : parseThen raw tail = .ok p) : p.z = Fp.one := by
  cases raw with
  | error => cases h
  | ok x => exact hz x p h

theorem finite_z (raw : Except BlsError Fp) (sign : Prop) [Decidable sign] (p : G1 Fp)
    (h : finiteSpec raw sign = .ok p) : p.z = Fp.one := by
  unfold finiteSpec at h
  refine parse_z raw (fun x => specTail x sign) ?_ p h
  intro x q eq
  dsimp only [specTail] at eq
  exact root_z x sign (Fp.sqrt (x * x * x + Fp.ofNat 4)) q eq

theorem uncompressed_z (k : BLSPubkey) (p : G1 Fp) (u : G1.uncompress k = .ok p)
    (nonzero : p.isInfinity ≠ true) : p.z = Fp.one := by
  rw [spec_encoding_eq] at u
  unfold parsedSpec at u
  simp only [specEncoding] at u
  split at u
  · cases u
  split at u
  · split at u
    · cases u
    · cases u
      exact False.elim (nonzero rfl)
  exact finite_z _ (k[0] &&& 0x20 ≠ 0) _ u

theorem valid_point (k : BLSPubkey) (p : G1 Fp) (h : G1.keyValidatePoint k = .ok p) :
    onCurve p ∧ p.z = Fp.one := by
  unfold G1.keyValidatePoint at h
  cases u : G1.uncompress k with
  | error e => rw [u] at h; cases h
  | ok q =>
    rw [u] at h
    change (if q.isInfinity then _ else _) = _ at h
    split at h
    · cases h
    rename_i nz
    split at h
    · cases h
    have eq : q = p := Except.ok.inj h
    subst p
    exact ⟨uncompress_onCurve u, uncompressed_z k q u nz⟩

def xy (p : G1 Fp) : BlsG1AddAffine.AffinePoint := ⟨(encodePoint p).x,(encodePoint p).y⟩

theorem checked_affine (k : BLSPubkey) (p : G1 Fp) (h : G1.keyValidatePoint k = .ok p) :
    BlsG1AddAffine.decodeAffine (xy p) = p := by
  have a := decode_encode p
  have x := congrArg (fun q : G1 Fp => q.x) a
  have y := congrArg (fun q : G1 Fp => q.y) a
  have z := (valid_point k p h).2
  unfold BlsG1AddAffine.decodeAffine xy
  dsimp only at *
  unfold decode at x y
  dsimp only at x y
  rw [x,y]
  change (⟨p.x,p.y,Fp.one⟩ : G1 Fp) = _
  rw [← z]

theorem mixed (acc : G1 Fp) (k : BLSPubkey) (p : G1 Fp) (h : G1.keyValidatePoint k = .ok p) :
    BlsG1AddAffine.reference (encodePoint acc) (xy p) = coordinates (G1.add acc p) := by
  rw [BlsG1AddAffine.reference,decode_encode,checked_affine k p h]

theorem loop_post (keys : Keys) (i : Nat) (acc : G1 Fp) (curve : onCurve acc) :
    match loop acc i keys with
    | .ok p => onCurve p
    | .error e => ∃ j, i ≤ j ∧ j < i + keys.length ∧ e = .invalidPubkey (some j) := by
  induction keys generalizing i acc with
  | nil => exact curve
  | cons k ks ih =>
    rw [loop]
    cases h : G1.keyValidatePoint k with
    | error e =>
      exact ⟨i,Nat.le_refl _,by simp,rfl⟩
    | ok p =>
      have post := ih (i+1) (G1.add acc p) (BlsG1Add.add_on_curve _ _ curve (valid_point k p h).1)
      dsimp only
      cases v : loop (G1.add acc p) (i+1) ks with
      | ok q => rw [v] at post;exact post
      | error e =>
        rw [v] at post
        obtain ⟨j,lo,hi,rfl⟩ := post
        exact ⟨j,by omega,by rw [List.length_cons];omega,rfl⟩

theorem eth_agrees (keys : Keys) : ethAggregatePubkeys keys.toArray =
    match reference keys with
    | .error e => .error e
    | .ok p => .ok (G1.compress p) := by
  unfold ethAggregatePubkeys reference
  cases aggregatePubkeyPoint keys.toArray <;> rfl

#print axioms mixed
#print axioms reference_cons
#print axioms loop_post
#print axioms eth_agrees
end Crypto.BlsAggregateKeys
