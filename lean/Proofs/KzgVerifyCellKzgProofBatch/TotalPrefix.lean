import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals

open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def add (xs : Array Fr) (term : Nat × Fr) := xs.modify term.1 (· + term.2)

def prefixSum (p : Prefix) (a : Values) (i : Nat) :=
  ((p.places.zip a.powers).toList.take i).foldl add (Array.replicate p.keys.size Fr.zero)

structure Batch (p : Prefix) (a : Values) (v : Input) : Prop where
  places : p.places.size = v.commitments.size
  powers : a.powers.size = v.commitments.size
  keys : a.points.size = p.keys.size
  terms : a.totals = weights p.keys.size p.places a.powers

variable {p : Prefix} {a : Values} {v : Input} {i j : Nat}
    {ys : List CosetEvals} {ps : List KZGProof}

theorem batch (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) : Batch p a v := by
  have parsed := BatchImages.ArrayLengths.parsed_size _ _ ok.commitmentsOK
  have rows : p.size = v.commitments.size := by simpa [Table.Prefix.size] using parsed
  refine ⟨p.sizes.2.trans rows,(Linear.lengths ok .proofs).2.2,?_,?_⟩
  · simpa only [List.toList_toArray,Prefix.keys] using BatchImages.ArrayLengths.parsed_size _ _ ok.cg
  · simpa only [List.toList_toArray,Prefix.keys,Prefix.places] using ok.totalsOK

theorem Batch.short (h : Batch p a v) : p.keys.size ≤ v.commitments.size :=
  p.sizes.1.trans_eq (p.sizes.2.symm.trans h.places)

theorem place (p : Prefix) (i : Nat) (hi : i < p.places.size) :
    p.places[i] < p.keys.size := by
  have all := distinct_indices p.rows
  rw [← scan_upstream] at all
  exact all _ (Array.getElem_mem hi)

theorem initial (p : Prefix) (a : Values) :
    prefixSum p a 0 = Array.replicate p.keys.size Fr.zero := by simp [prefixSum]

theorem size (p : Prefix) (a : Values) (i : Nat) : (prefixSum p a i).size = p.keys.size := by
  have keep (es : List (Nat × Fr)) (xs : Array Fr) : (es.foldl add xs).size = xs.size := by
    induction es generalizing xs with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons,ih]; simp [add]
  exact (keep _ _).trans (Array.size_replicate ..)

theorem Batch.advance (h : Batch p a v) (lt : i < v.commitments.size) :
    prefixSum p a (i+1) = (prefixSum p a i).modify (p.places[i]'(lt.trans_eq h.places.symm))
      (· + a.powers[i]'(lt.trans_eq h.powers.symm)) := by
  have fit : i < (p.places.zip a.powers).toList.length := by
    simp [h.places,h.powers,lt]
  rw [prefixSum,List.take_succ_eq_append_getElem fit,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,Array.getElem_toList,Array.getElem_zip,add,prefixSum]

theorem Batch.finish (h : Batch p a v) :
    prefixSum p a v.commitments.size = a.totals := by
  have fit : (p.places.zip a.powers).toList.length ≤ v.commitments.size := by
    simp [h.places,h.powers]
  rw [prefixSum,List.take_of_length_le fit,h.terms,weights,← Array.foldl_toList]
  rfl

theorem changed (xs : Array Fr) (x : Fr) (lt : i < xs.size) :
    (xs.modify i (· + x))[i]'(by simpa) = xs[i] + x := by
  simp [Array.getElem_modify]

theorem unchanged (xs : Array Fr) (x : Fr) (lt : j < xs.size) (ne : j ≠ i) :
    (xs.modify i (· + x))[j]'(by simpa) = xs[j] := by
  simp [Array.getElem_modify,Ne.symm ne]

#print axioms batch
#print axioms Batch.short
#print axioms place
#print axioms initial
#print axioms size
#print axioms Batch.advance
#print axioms Batch.finish
#print axioms changed
#print axioms unchanged
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
