import Proofs.KzgVerifyCellKzgProofBatch.InterpolationWork
import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words residue slot scalar_same)
open FrInverse (encodeValue encoded_canonical)
open Table (Room)
open CellRow (make)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

variable {l : Layout} {v : Input} {y : Values} {es : Array CosetEvals} {i j : Nat}
  {k : Stack} {m n t : Arm64.Memory} {sum coeff : Array Fr}

def temporary (l : Layout) (v : Input) := BatchImages.Workspace.slot (l.scratch v) 262176 32

theorem temporary_info (r : Room l v k) :
    BatchImages.Workspace.Usable (l.scratch v) 262176 32 ∧
    (temporary l v).Disjoint (area l v) := by
  have w := r.space.valid.workspace r.ready.space
  have := w.space
  exact ⟨w.usable _ _ (by decide) (by omega),w.separate (by decide) (by omega)⟩

theorem temporary_column (r : Room l v k) (a : Nat) (lt : a < 10) :
    (temporary l v).Disjoint (Columns.area l v a) := by
  have w := r.space.valid.workspace r.ready.space
  apply w.separate
  all_goals
    have := w.space
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [Columns.offset,Columns.bytes]
      omega
    | _+10 => omega

theorem temporary_point (r : Room l v k) (b : Linear) :
    (temporary l v).Disjoint (b.output l v) := by
  have w := r.space.valid.workspace r.ready.space
  apply w.separate
  all_goals have := w.space; cases b <;> simp [Linear.result] <;> omega

theorem Work.move (h : Work l v y es i j sum coeff m) (r : Room l v k)
    (same : ∀ q, (l.scratch v).Contains q → ¬(temporary l v).Contains q → t.cells q = m.cells q) :
    Work l v y es i j sum coeff t := by
  have col (a : Nat) (ha : a < 10) : Unchanged m t (Columns.area l v a) :=
    fun q hit => same q ((Columns.usable r.space.valid r.ready a (by omega)).inside q hit)
      (fun bad => temporary_column r a ha q ⟨bad,hit⟩)
  have scalar (a : Nat) (hi : a < 64) : residue t (cell l v a).base = residue m (cell l v a).base :=
    scalar_same (location r hi).1 rfl (fun q hit =>
      same q ((usable r).inside q ((location r hi).2 q hit))
        (fun bad => (temporary_info r).2 q ⟨bad,(location r hi).2 q hit⟩))
  refine ⟨h.row,h.next.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ _ lt q hit => col 4 (by decide) q (row_inside r lt q hit)),?_,
    ⟨h.inner.width,h.inner.count,h.inner.bound,?_,?_⟩⟩
  · intro a ha
    have loc := factor_in r h.row.lt (ha.trans_eq h.row.len)
    exact (scalar_same loc.1 rfl (fun q hit => col 4 (by decide) q
      (row_inside r h.row.lt q (loc.2 q hit)))).trans (h.factors a ha)
  · exact fun a hi lt => (scalar a hi).trans (h.inner.written a hi lt)
  · exact fun a hi le => (scalar a hi).trans (h.inner.pending a hi le)

theorem Work.advance (h : Work l v y es i j sum coeff m) (r : Room l v k) (hi : j < 64)
    (src : Region) (value : residue m src.base = encodeValue
      ((sum[j]'(hi.trans_eq h.row.width.symm)) + (coeff[j]'(hi.trans_eq h.row.len.symm)) * h.row.power))
    (copy : t = Totals.copied m src.base (cell l v j).base) :
    Work l v y es i (j+1) sum coeff t := by
  subst t
  have out := Totals.copy_result m src (cell l v j) (location r hi).1 rfl
  have col (a : Nat) (ha : a < 10) :
      Unchanged m (Totals.copied m src.base (cell l v j).base) (Columns.area l v a) :=
    fun q hit => out.frame q (fun bad => column r (i := a) (by omega) q ⟨(location r hi).2 q bad,hit⟩)
  refine ⟨h.row,h.next.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ _ lt q hit => col 4 (by decide) q (row_inside r lt q hit)),?_,
    h.inner.advance r hi (out.result.trans value) ?_⟩
  · intro a ha
    have loc := factor_in r h.row.lt (ha.trans_eq h.row.len)
    exact (scalar_same loc.1 rfl (fun q hit => col 4 (by decide) q
      (row_inside r h.row.lt q (loc.2 q hit)))).trans (h.factors a ha)
  · intro a ha ne q hit
    apply out.frame
    intro bad
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact separate r lt hi q ⟨hit,bad⟩
    · exact separate r gt ha q ⟨bad,hit⟩

#print axioms temporary_info
#print axioms temporary_column
#print axioms temporary_point
#print axioms Work.move
#print axioms Work.advance
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
