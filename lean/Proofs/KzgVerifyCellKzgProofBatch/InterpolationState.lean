import Proofs.KzgVerifyCellKzgProofBatch.InterpolationRowsLayout
import Proofs.KzgVerifyCellKzgProofBatch.Powers

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 36000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator

open EthLib.Cryptography.Kzg (CosetEvals interpolateCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open Crypto.BlsMillerLoop (Stack Unchanged)
open FrInverse (encodeValue)
open BatchInverse (residue scalar_same)
open CellRow (Holds make)
open Table (Room)

structure Source (l : Layout) (v : Input) (a : Values) (es : Array CosetEvals)
    (i : Nat) (m : Arm64.Memory) : Prop where
  batch : Batch a v es
  power : ∀ j (hi : j < a.powers.size), residue m (Powers.cell l v j).base = encodeValue a.powers[j]
  shift : ∀ j (hi : j < a.shifts.size), residue m (Shifts.cell l v j).base = encodeValue a.shifts[j]
  remaining : ∀ j (hi : j < es.size), i ≤ j → Holds (make l v j) m es[j]

structure Progress (l : Layout) (v : Input) (a : Values) (es : Array CosetEvals)
    (i : Nat) (m : Arm64.Memory) : Prop extends Source l v a es i m where
  bound : i ≤ v.commitments.size
  result : ∃ sum, prefixSum a es i = .ok sum ∧ sum.size = 64 ∧ Stored l v sum m

variable {l : Layout} {v : Input} {a : Values} {es : Array CosetEvals}
  {i j : Nat} {m t : Arm64.Memory} {k : Stack} {ys : List CosetEvals}

theorem Source.start (r : Room l v k) (b : Batch a v ys.toArray)
    (power : ∀ j (hi : j < a.powers.size), residue t (Powers.cell l v j).base = encodeValue a.powers[j])
    (shift : ∀ j (hi : j < a.shifts.size), residue t (Shifts.cell l v j).base = encodeValue a.shifts[j])
    (cells : CellRow.Stored l v ys m) (same : Unchanged m t (Columns.area l v 4)) :
    Source l v a ys.toArray 0 t := by
  refine ⟨b,power,shift,?_⟩
  intro j hi _
  have lt := hi.trans_eq b.cells
  rw [List.getElem_toArray]
  exact (cells j (by simpa using hi)).keep (CellRow.make_valid r.space.valid r.ready lt)
    (fun q hit => same q (row_inside r lt q hit))

theorem Source.move (h : Source l v a es i m) (r : Room l v k) (le : i ≤ j)
    (p : Unchanged m t (Columns.area l v 5)) (s : Unchanged m t (Columns.area l v 7))
    (e : ∀ d, j ≤ d → d < v.commitments.size → Unchanged m t (make l v d).poly) :
    Source l v a es j t := by
  refine ⟨h.batch,?_,?_,?_⟩
  · intro d hi
    have b := Powers.location r (hi.trans_eq h.batch.powers)
    exact (scalar_same b.1 rfl (fun q hit => p q (b.2.1 q hit))).trans (h.power d hi)
  · intro d hi
    have b := Shifts.location r (hi.trans_eq h.batch.shifts)
    exact (scalar_same b.1 rfl (fun q hit => s q (b.2 q hit))).trans (h.shift d hi)
  · intro d hi ge
    have lt := hi.trans_eq h.batch.cells
    exact (h.remaining d hi (le.trans ge)).keep (CellRow.make_valid r.space.valid r.ready lt)
      (e d ge lt)

theorem Source.progress (h : Source l v a es 0 m)
    (zero : ∀ j < 64, residue m (cell l v j).base = encodeValue (0 : Fr)) :
    Progress l v a es 0 m :=
  ⟨h,Nat.zero_le _,_,initial a es,Array.size_replicate ..,init l v m zero⟩

theorem Progress.complete (h : Progress l v a es v.commitments.size m) :
    Stored l v a.sum m := by
  obtain ⟨sum,eq,_,stored⟩ := h.result
  have same := Except.ok.inj (eq.symm.trans h.batch.finish)
  rwa [← same]

#print axioms Source.start
#print axioms Source.move
#print axioms Source.progress
#print axioms Progress.complete
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
