import Proofs.KzgVerifyBlobKzgProofBatch.RowInvariant

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.BatchInverse (scalar_same residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open EthLib.Cryptography.Bls (Fr)

namespace BlobRow

/-- Effects on the caller's workspace. The child stack lies outside that workspace. -/
def Writes (r : BlobRow) (d : Column) (m t : Arm64.Memory) :=
  ∀ p, r.scratch.Contains p → ¬r.temp.Contains p → ¬(d.cell r.scratch r.count r.index).Contains p →
    t.cells p = m.cells p

variable {r : BlobRow} {d e : Column} {m t : Arm64.Memory}

theorem Writes.poly (h : r.Writes d m t) (v : r.Valid) (p : Address) (hit : r.poly.Contains p) :
    t.cells p = m.cells p := by
  exact h p (v.buffer.inside _ hit) (fun mem => v.work.2.2.2.1 p ⟨hit,mem⟩)
    (fun mem => Column.early v.ready v.range d (x := 0) (l := 131072) (by decide) p ⟨hit,mem⟩)

theorem Writes.other (h : r.Writes d m t) (v : r.Valid) {j : Nat} (lt : j < r.count)
    (ne : e ≠ d ∨ j ≠ r.index) (p : Address) (hit : (e.cell r.scratch r.count j).Contains p) :
    t.cells p = m.cells p := by
  refine h p ((Column.usable v.ready lt e).inside p hit) (fun mem => ?_) (fun mem => ?_)
  · exact Column.early v.ready lt e (x := 131072) (l := 393216) (by decide) p ⟨mem,hit⟩
  · exact Column.apart v.ready lt v.range ne p ⟨hit,mem⟩

theorem Writes.previous (h : r.Writes d m t) (v : r.Valid) :
    Preserves r.scratch r.count r.index m t :=
  fun _ lt _ => h.other v (lt.trans v.range) (.inr lt.ne)

theorem Writes.point (h : r.Writes d m t) (v : r.Valid) (ne : Column.cg ≠ d) {x : Point}
    (old : HasPoint m (Column.cg.cell r.scratch r.count r.index) x) :
    HasPoint t (Column.cg.cell r.scratch r.count r.index) x :=
  old.move (same_point (Column.usable v.ready v.range .cg).valid rfl (h.other v v.range (.inl ne)))

theorem Writes.scalar (h : r.Writes d m t) (v : r.Valid) (ne : e ≠ d) (width : e.width = 32) {x : Fr}
    (old : residue m (e.cell r.scratch r.count r.index).base = encodeValue x) :
    residue t (e.cell r.scratch r.count r.index).base = encodeValue x :=
  (scalar_same (Column.usable v.ready v.range e).valid width (h.other v v.range (.inl ne))).trans old

theorem Writes.inputs (h : r.Writes .zs m t) (v : r.Valid) {b : Blob} {c : Bytes48}
    (parsed : Parsed r b m 0)
    (hash : Crypto.ChaCha20.readBytes t r.z.base 32 = Challenge.referenceBytes b c) :
    Inputs r b c t := BlobRow.inputs v parsed (h.poly v) hash

theorem Writes.advance (h : r.Writes .ys m t) (v : r.Valid) {b : Blob} {c : Bytes48}
    (data : Inputs r b c m) :
    residue t r.z.base = encodeValue (computeChallenge b ⟨c⟩) :=
  h.scalar v (e := .zs) (by decide) rfl data.z

end BlobRow

theorem Hash.Layout.inside (l : Hash.Layout) (v : l.row.Valid) :
    ∀ p, l.hashWork.Contains p → l.row.temp.Contains p :=
  regionSlice_inside _ _ _ v.work.1.valid (by change 8 + 131232 ≤ 393216;decide)

#print axioms BlobRow.Writes.poly
#print axioms BlobRow.Writes.other
#print axioms BlobRow.Writes.previous
#print axioms BlobRow.Writes.point
#print axioms BlobRow.Writes.scalar
#print axioms BlobRow.Writes.inputs
#print axioms BlobRow.Writes.advance
#print axioms Hash.Layout.inside
end Crypto.Kzg.VerifyBlobKzgProofBatch
