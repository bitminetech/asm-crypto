import Proofs.KzgVerifyBlobKzgProofBatch.Result
import Proofs.KzgVerifyKzgProof.Point

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open EthLib.Cryptography.Kzg (KzgError Bytes48 Blob bytesToKzgCommitment bytesToKzgProof
  validateKzgG1Point blobToPolynomial Polynomial evaluatePolynomialInEvaluationForm
  computeChallenge uncompressG1)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.VerifyKzgProof (validation)
open BatchResult

variable {v : Input} {a : Batch} {cb pb : Bytes48} {b : Blob} {i : Nat}
  {c p : Point} {z y : Fr} {poly : Polynomial} {e : KzgError}

def push (a : Batch) (cb pb : Bytes48) (c p : Point) (z y : Fr) : Batch :=
  let (cs,cg,zs,ys,ps,pg) := a
  (cs.push ⟨cb⟩, cg.push c, zs.push z, ys.push y, ps.push ⟨pb⟩, pg.push p)

theorem bad_commitment (h : validateKzgG1Point cb = .error e) :
    collect a ((b,cb,pb),i) = .error (.invalidCommitment (some i)) := by
  simp only [collect]
  unfold bytesToKzgCommitment
  rw [(validation _).1,h]
  rfl

theorem bad_blob (hc : validateKzgG1Point cb = .ok c)
    (bad : blobToPolynomial b = .error e) : collect a ((b,cb,pb),i) = .error e := by
  simp only [collect]
  unfold bytesToKzgCommitment
  rw [(validation _).1,hc,bad]
  rfl

theorem bad_proof (hc : validateKzgG1Point cb = .ok c)
    (parsed : blobToPolynomial b = .ok poly) (hz : computeChallenge b ⟨cb⟩ = z)
    (hy : evaluatePolynomialInEvaluationForm poly z = .ok y)
    (bad : validateKzgG1Point pb = .error e) :
    collect a ((b,cb,pb),i) = .error (.invalidProof (some i)) := by
  simp only [collect]
  unfold bytesToKzgCommitment bytesToKzgProof
  rw [(validation cb).1,hc,parsed,(validation pb).1,bad]
  change (do
    let _ ← evaluatePolynomialInEvaluationForm poly (computeChallenge b ⟨cb⟩)
    throw (KzgError.invalidProof (some i))) = _
  rw [hz,hy]
  rfl

theorem accepted (hc : validateKzgG1Point cb = .ok c)
    (parsed : blobToPolynomial b = .ok poly) (hz : computeChallenge b ⟨cb⟩ = z)
    (hy : evaluatePolynomialInEvaluationForm poly z = .ok y)
    (hp : validateKzgG1Point pb = .ok p) :
    collect a ((b,cb,pb),i) = .ok (push a cb pb c p z y) := by
  simp only [collect]
  unfold bytesToKzgCommitment bytesToKzgProof
  rw [(validation cb).1,hc,parsed,(validation pb).1,hp]
  change (do
    let value ← evaluatePolynomialInEvaluationForm poly (computeChallenge b ⟨cb⟩)
    let u ← uncompressG1 cb
    let w ← uncompressG1 pb
    pure (push a cb pb u w (computeChallenge b ⟨cb⟩) value)) = _
  rw [hz,hy,(validation _).2 _ hc,(validation _).2 _ hp]
  rfl

/-- At the loop head the first i rows have succeeded. Nothing is assumed
about bytes in the remaining rows. -/
structure Prefix (v : Input) (i : Nat) (a : Batch) : Prop where
  space : required v.blobs.size ≤ v.capacity
  commitments : v.commitments.size = v.blobs.size
  proofs : v.proofs.size = v.blobs.size
  bound : i ≤ v.blobs.size
  done : ((rows v).toList.take i).foldlM collect empty = .ok a

theorem Prefix.start (room : required v.blobs.size ≤ v.capacity)
    (cs : v.commitments.size = v.blobs.size) (ps : v.proofs.size = v.blobs.size) :
    Prefix v 0 empty := ⟨room, cs, ps, Nat.zero_le _, by simp; rfl⟩

theorem Prefix.size (h : Prefix v i a) : (rows v).toList.length = v.blobs.size := by
  simp [rows,h.commitments,h.proofs]

theorem Prefix.aligned (h : Prefix v i a) : Aligned i a := by
  have ha := collect_all _ (n := 0) (a := empty) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ h.done
  simpa only [List.length_take,h.size,Nat.min_eq_left h.bound,Nat.zero_add] using ha

def row (v : Input) (i : Nat) (lt : i < v.blobs.size) (cs : v.commitments.size = v.blobs.size)
    (ps : v.proofs.size = v.blobs.size) : Item :=
  ((v.blobs[i], v.commitments[i]'(by omega), v.proofs[i]'(by omega)), i)

theorem Prefix.next (h : Prefix v i a) (lt : i < v.blobs.size) :
    ((rows v).toList.take (i+1)).foldlM collect empty =
      collect a (row v i lt h.commitments h.proofs) := by
  have hi : i < (rows v).toList.length := by rwa [h.size]
  have get : (rows v).toList[i] = row v i lt h.commitments h.proofs := by
    simp [rows,row]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, get, List.foldlM_append, h.done]
  change (collect a (row v i lt h.commitments h.proofs) >>= fun x => .ok x) = _
  cases collect a (row v i lt h.commitments h.proofs) <;> rfl

theorem Prefix.step (h : Prefix v i a) (lt : i < v.blobs.size) {u : Batch}
    (ok : collect a (row v i lt h.commitments h.proofs) = .ok u) :
    Prefix v (i+1) u :=
  ⟨h.space,h.commitments,h.proofs,lt,(h.next lt).trans ok⟩

theorem Prefix.reject (h : Prefix v i a) (lt : i < v.blobs.size)
    (bad : collect a (row v i lt h.commitments h.proofs) = .error e) :
    reference v = (errorCode e, none) := by
  have fail : (rows v).toList.foldlM collect empty = .error e := by
    rw [← List.take_append_drop (i+1) (rows v).toList, List.foldlM_append, h.next lt, bad]
    rfl
  rw [reference,run,if_neg (Nat.not_lt.mpr h.space),checked v h.commitments h.proofs,
    ← Array.foldlM_toList, fail]
  rfl

theorem Prefix.finished (h : Prefix v i a) (stop : v.blobs.size ≤ i) :
    Aligned v.blobs.size a ∧ reference v = (0, some (verdict v.setup a)) := by
  apply reference_pairing v h.space h.commitments h.proofs a
  rw [← Array.foldlM_toList]
  have done := h.done
  rwa [List.take_of_length_le (h.size.le.trans stop)] at done

#print axioms bad_commitment
#print axioms bad_blob
#print axioms bad_proof
#print axioms accepted
#print axioms Prefix.start
#print axioms Prefix.aligned
#print axioms Prefix.next
#print axioms Prefix.step
#print axioms Prefix.reject
#print axioms Prefix.finished

end Crypto.Kzg.VerifyBlobKzgProofBatch
