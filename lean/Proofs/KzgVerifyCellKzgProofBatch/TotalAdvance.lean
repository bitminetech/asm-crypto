import Proofs.KzgVerifyCellKzgProofBatch.TotalClear

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open FrInverse (encodeValue)
open BatchInverse (residue scalar_same)
open Table (Prefix Room)

variable {m t : Arm64.Memory} {l : Layout} {v : Input} {p : Prefix} {a : Values}
  {i j d : Nat} {f : Stack}

theorem location (r : Room l v f) (lt : j < v.commitments.size) :
    (cell l v j).Valid ∧ Within (cell l v j) (area l v) := by
  have valid : (area l v).Valid := (Columns.usable r.space.valid r.ready 6 (by decide)).valid
  have fit : 32 * j + 32 ≤ (area l v).bytes := by change _ ≤ 32*v.commitments.size; omega
  exact ⟨regionSlice_valid _ _ _ valid fit,regionSlice_inside _ _ _ valid fit⟩

theorem apart (r : Room l v f) (lt : i < v.commitments.size) (le : j < v.commitments.size)
    (ne : i ≠ j) : (cell l v i).Disjoint (cell l v j) := by
  have valid : (area l v).Valid := (Columns.usable r.space.valid r.ready 6 (by decide)).valid
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact regionSlices_disjoint _ _ _ _ _ valid (by omega)
      (by change 32 * j + 32 ≤ 32*v.commitments.size; omega)
  · exact fun q hit => regionSlices_disjoint _ (32 * j) 32 (32 * i) 32 valid
      (by omega) (by change _ ≤ 32*v.commitments.size; omega) q ⟨hit.2,hit.1⟩

theorem Stored.keep (h : Stored l v p a i m) (r : Room l v f)
    (same : Unchanged m t (area l v)) : Stored l v p a i t := by
  refine ⟨h.batch,h.bound,?_⟩
  intro j lt
  have info := location r (lt.trans_le h.batch.short)
  exact (scalar_same info.1 rfl (fun q hit => same q (info.2 q hit))).trans (h.values j lt)

theorem Stored.step (h : Stored l v p a i m) (r : Room l v f)
    (lt : i < v.commitments.size) (pos : d = p.places[i]'(lt.trans_eq h.batch.places.symm))
    (written : ∀ (hd : d < p.keys.size), residue t (cell l v d).base =
      encodeValue ((prefixSum p a i)[d]'(hd.trans_eq (size p a i).symm) +
        a.powers[i]'(lt.trans_eq h.batch.powers.symm)))
    (away : ∀ q, (area l v).Contains q → ¬(cell l v d).Contains q → t.cells q = m.cells q) :
    Stored l v p a (i+1) t := by
  subst d
  have atIndex := place p i (lt.trans_eq h.batch.places.symm)
  refine ⟨h.batch,lt,?_⟩
  intro j hj
  have eq : ∀ b : j < (prefixSum p a (i+1)).size,
      residue t (cell l v j).base = encodeValue (prefixSum p a (i+1))[j] := by
    rw [h.batch.advance lt]
    intro b
    by_cases same : j = p.places[i]'(lt.trans_eq h.batch.places.symm)
    · subst j
      rw [Array.getElem_modify_self]
      exact written atIndex
    · rw [unchanged _ _ (hj.trans_eq (size p a i).symm) same]
      have info := location r (hj.trans_le h.batch.short)
      refine (scalar_same info.1 rfl ?_).trans (h.values j hj)
      intro q hit
      exact away q (info.2 q hit) (fun bad =>
        apart r (hj.trans_le h.batch.short) (atIndex.trans_le h.batch.short) same q ⟨hit,bad⟩)
  exact eq _

theorem Stored.result (h : Stored l v p a v.commitments.size m) (j : Nat)
    (lt : j < p.keys.size) (bound : j < a.totals.size) :
    residue m (cell l v j).base = encodeValue a.totals[j] := by
  generalize eq : a.totals = xs at bound ⊢
  rw [← h.batch.finish] at eq
  subst xs
  exact h.values j lt

#print axioms location
#print axioms apart
#print axioms Stored.keep
#print axioms Stored.step
#print axioms Stored.result
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
