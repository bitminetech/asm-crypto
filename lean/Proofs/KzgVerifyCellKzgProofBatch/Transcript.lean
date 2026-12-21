import Proofs.KzgVerifyCellKzgProofBatch.ProofValues
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals computeVerifyCellKzgProofBatchChallenge
  bytesToKzgProof validateKzgG1Point)
open Crypto.Reference.KzgCellIndices
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (Packed Request Lengths pack array_success)
open CellChallenge (Entry ethLibChallenge)
open VerifyKzgProof (validation)
open Table (Prefix)

def request (v : Input) (p : Prefix) : Request :=
  ⟨p.keys.map KZGCommitment.bytes,p.places.map UInt64.ofNat,
    (v.indices.map indexValue).toArray.map UInt64.ofNat,v.cells,v.proofs⟩

variable {v : Input} {p : Prefix} {ys : Array CosetEvals} {ps : Array KZGProof} {es : Array Entry}

structure Content (v : Input) (p : Prefix) (ys : Array CosetEvals) (ps : Array KZGProof)
    (es : Array Entry) : Prop where
  packed : Packed (request v p) ys es
  count : es.size = v.commitments.size
  places : es.map (fun e => e.commitmentIndex.toNat) = p.places
  indices : es.map (fun e => e.cellIndex.toNat) = (v.indices.map indexValue).toArray
  proofs : es.map (fun e => KZGProof.mk e.proof) = ps

theorem proofBytes (ok : Parsed v p.rows.toArray ys ps) : v.proofs.map KZGProof.mk = ps := by
  obtain ⟨size,each⟩ := array_success _ _ _ ok.proofsOK
  rw [Array.size_zipIdx] at size
  apply Array.ext
  · rw [Array.size_map,size]
  intro i hi hj
  have eq := each i (by simpa only [Array.size_zipIdx,← size] using hj) hj
  rw [Array.getElem_map]
  rw [Array.getElem_zipIdx,readProof,bytesToKzgProof,(validation _).1] at eq
  cases hp : validateKzgG1Point v.proofs[i] <;> rw [hp] at eq
  · contradiction
  · exact Except.ok.inj eq

private theorem unword (a : Array Nat) (bound : ∀ i ∈ a, i < 2^64) :
    (a.map UInt64.ofNat).map UInt64.toNat = a := by
  apply Array.ext
  · simp
  intro i hi hj
  rw [Array.getElem_map,Array.getElem_map]
  change a[i] % 2^64 = a[i]
  exact Nat.mod_eq_of_lt (bound _ (Array.getElem_mem hj))

theorem build (ok : Parsed v p.rows.toArray ys ps)
    (size : p.size = v.commitments.size) (bound : p.keys.size < 2^64) :
    ∃ es, Content v p ys ps es := by
  have n : (request v p).n = v.commitments.size := by
    simp only [Request.n,request,Array.size_map,p.sizes.2,size]
  have len : Lengths (request v p) := by
    unfold Lengths
    rw [n]
    exact ⟨by simp [request,ok.indices],ok.cells,ok.proofs⟩
  obtain ⟨es,good⟩ := pack (request v p) len ys ok.cellsOK
  have places : ∀ i ∈ p.places, i < 2^64 := by
    rw [Table.Prefix.places,scan_upstream]
    rw [Table.Prefix.keys,scan_upstream] at bound
    exact fun i hi => lt_trans (distinct_indices _ i hi) bound
  have indices : ∀ i ∈ (v.indices.map indexValue).toArray, i < 2^64 := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (show i ∈ v.indices.map indexValue by simpa using hi)
    have valid := ok.valid
    unfold check at valid
    split at valid
    · rename_i all
      exact lt_trans (of_decide_eq_true (List.all_eq_true.mp all b hb)) (by decide)
    contradiction
  refine ⟨es,good,good.size.trans n,?_,?_,?_⟩
  · rw [← unword _ places,← show es.map (fun e => e.commitmentIndex) =
        p.places.map UInt64.ofNat from good.commits,Array.map_map]
    rfl
  · rw [← unword _ indices,← show es.map (fun e => e.cellIndex) =
        (v.indices.map indexValue).toArray.map UInt64.ofNat from good.indices,Array.map_map]
    rfl
  · rw [← proofBytes ok,← show es.map (fun e => e.proof) = v.proofs from good.proofs,Array.map_map]
    rfl

theorem Content.challenge (h : Content v p ys ps es) :
    ethLibChallenge (p.keys.map KZGCommitment.bytes) es =
      computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys ps := by
  rw [ethLibChallenge,h.places,h.indices,h.packed.evals,h.proofs,Array.map_map]
  simp [Function.comp_def]

#print axioms proofBytes
#print axioms build
#print axioms Content.challenge
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
