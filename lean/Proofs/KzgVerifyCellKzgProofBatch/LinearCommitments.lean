import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice_inside)
open Table (Prefix Room)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals uncompressG1)

variable {l : Layout} {v : Input} {f : Stack} {m t : Arm64.Memory} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {a : Values}

theorem commitmentData (l : Layout) (v : Input) (kept : Nat) :
    (commitments.request l v kept).data.base = (Columns.area l v 2).base := by
  change (BatchImages.Workspace.slot (l.scratch v) (278528 + 16*v.commitments.size) _).base = _
  simp only [Columns.area,Columns.offset,Columns.bytes]
  rw [show 278528 + 8*v.commitments.size + 8*v.commitments.size = 278528 + 16*v.commitments.size by omega]
  rfl

theorem commitmentTable (l : Layout) (v : Input) (kept : Nat) :
    (commitments.request l v kept).table.base = (Columns.area l v 6).base := by
  change (BatchImages.Workspace.slot (l.scratch v) (278528 + 2384*v.commitments.size) _).base = _
  have eq : Columns.offset v.commitments.size 6 = 278528 + 2384*v.commitments.size := by
    simp only [Columns.offset,Columns.bytes];omega
  rw [Columns.area,eq]
  rfl

theorem commitmentSlot (l : Layout) (v : Input) (i : Nat) :
    pointSlot (Columns.area l v 2) i = Table.destination l v i := by
  have eq : (PointRow.make l v false i i).array = Columns.area l v 2 :=
    PointRow.make_array l v false i i
  rw [← eq]
  refine congrArg (fun b => Crypto.Baseline.Region.mk b 144) ?_
  change (PointRow.make l v false i i).array.base + BitVec.ofNat 64 (144 * i) = _
  rw [BitVec.add_comm,BitVec.ofNat_mul,BitVec.mul_comm]
  exact (PointRow.make l v false i i).output_base

theorem retained (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (i : Nat) (lt : i < p.keys.size) (hi : i < a.points.size) :
    uncompressG1 p.keys[i].bytes = .ok a.points[i] := by
  have cg : p.keys.toList.toArray.mapM (fun c => uncompressG1 c.bytes) = .ok a.points := by
    simpa only [Table.Prefix.keys,Array.toArray_toList,List.toList_toArray] using ok.cg
  simpa using mapped cg (i := i) (by simpa using lt) hi

theorem commitmentInputs (r : Room l v f)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (checked : Table.Points l v p m) (held : Unchanged m t (Columns.area l v 2))
    (totals : Totals.Stored l v p a v.commitments.size t) :
    Data commitments l v a t := by
  have b := totals.batch
  constructor
  · intro i hi
    change i < a.points.size at hi
    have lt := hi.trans_eq b.keys
    have small := lt.trans_le b.short
    obtain ⟨x,decoded,point⟩ := checked i lt
    have eq := retained ok i lt hi
    rw [decoded] at eq
    have hx := Except.ok.inj eq
    subst x
    have slot : pointSlot (commitments.request l v a.points.size).data i = Table.destination l v i := by
      rw [← commitmentSlot]
      unfold pointSlot Crypto.HMACSHA256.regionSlice
      rw [commitmentData]
    rw [slot]
    have valid := PointRow.make_valid r.space.valid r.ready false small (Nat.le_refl i)
    refine point.move (same_point valid.buffer.valid rfl ?_)
    intro q hit
    apply held q
    rw [← commitmentSlot] at hit
    exact regionSlice_inside _ _ _ (Columns.usable r.space.valid r.ready 2 (by decide)).valid
      (by change 144 * i + 144 ≤ 144*v.commitments.size;omega) q hit
  · intro i hi
    have lt : i < p.keys.size := (hi.trans_eq (lengths ok commitments).2.2).trans_eq b.keys
    have eq : (BatchInverse.slot (commitments.request l v a.points.size).table i).base =
        (Totals.cell l v i).base := by
      unfold Totals.cell BatchInverse.slot Crypto.HMACSHA256.regionSlice
      rw [commitmentTable]
      rfl
    change BatchInverse.residue t (BatchInverse.slot _ i).base = _
    rw [eq]
    exact totals.result i lt hi

#print axioms commitmentData
#print axioms commitmentTable
#print axioms commitmentSlot
#print axioms retained
#print axioms commitmentInputs
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
