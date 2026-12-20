import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult
import Proofs.KzgVerifyBlobKzgProofBatch.Linear

set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready Usable slot)
open Crypto.Kzg.G1Fft (HasPoint same_point pointSlot)
open Crypto.Kzg.BatchInverse (scalar_same residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

inductive Column where
  | cg | pg | zs | ys
  deriving DecidableEq

namespace Column
def start : Column → Nat → Nat
  | .cg, _ => 532480
  | .pg, n => 532480 + 144*n
  | .zs, n => 532480 + 288*n
  | .ys, n => 532480 + 320*n

def width : Column → Nat
  | .cg | .pg => 144
  | .zs | .ys => 32

def cell (d : Column) (r : Region) (n i : Nat) :=
  slot r (d.start n + d.width * i) d.width

variable {r : Region} {n i j cap : Nat} {d e : Column}

theorem usable (h : Ready r cap n) (hi : i < n) (d : Column) :
    Usable r (d.start n + d.width * i) d.width := by
  have := h.space
  cases d <;> apply h.usable <;> simp only [start,width] <;> omega

theorem apart (h : Ready r cap n) (hi : i < n) (hj : j < n) (ne : d ≠ e ∨ i ≠ j) :
    (d.cell r n i).Disjoint (e.cell r n j) := by
  have := h.space
  have order : d.start n + d.width * i + d.width ≤ e.start n + e.width * j ∨
      e.start n + e.width * j + e.width ≤ d.start n + d.width * i := by
    cases d <;> cases e <;> simp [start,width] at ne ⊢ <;> omega
  have fit (k : Nat) (lt : k < n) (a : Column) : 8 + (a.start n + a.width * k) + a.width ≤ r.bytes := by
    cases a <;> simp only [start,width] <;> omega
  rcases order with f | f
  · exact h.separate f (fit _ hj e)
  · exact fun p hit => h.separate f (fit _ hi d) p hit.symm

theorem early (h : Ready r cap n) (hi : i < n) (d : Column) {x l : Nat} (stop : x+l ≤ 532480) :
    (slot r x l).Disjoint (d.cell r n i) := by
  have := h.space
  unfold cell
  cases d <;> apply h.separate <;> simp only [start,width] <;> omega

theorem point_output (b : BlobRow) (src : Region) (proof : Bool) :
    (b.point src proof).output = (if proof then pg else cg).cell b.scratch b.count b.index := by
  cases proof <;> rfl

theorem scalar_output (b : BlobRow) :
    b.z = zs.cell b.scratch b.count b.index ∧ b.y = ys.cell b.scratch b.count b.index :=
  ⟨rfl,rfl⟩

theorem proof_slot (r : Region) (n i : Nat) (l : Linear) (h : l ≠ .differences) :
    pointSlot (l.request r n).data i = pg.cell r n i := by
  cases l <;> first | contradiction | skip
  all_goals
    change (⟨r.base + BitVec.ofNat 64 (8+(532480 + 144*n)) + BitVec.ofNat 64 (144 * i),144⟩ : Region) =
      ⟨r.base + BitVec.ofNat 64 (8+(532480 + 144*n + 144 * i)),144⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc 8]

end Column

structure Values where
  commitment : Point
  proof : Point
  z : Fr
  y : Fr

structure Stored (r : Region) (n i : Nat) (m : Arm64.Memory) (x : Values) : Prop where
  commitment : HasPoint m (Column.cg.cell r n i) x.commitment
  proof : HasPoint m (Column.pg.cell r n i) x.proof
  z : residue m (Column.zs.cell r n i).base = encodeValue x.z
  y : residue m (Column.ys.cell r n i).base = encodeValue x.y

variable {r : Region} {n i cap : Nat} {m t : Arm64.Memory} {x : Values}

theorem Stored.keep (h : Stored r n i m x) (ready : Ready r cap n) (hi : i < n)
    (same : ∀ (d : Column) (p : Address), (d.cell r n i).Contains p → t.cells p = m.cells p) :
    Stored r n i t x := by
  exact ⟨h.commitment.move (same_point (Column.usable ready hi .cg).valid rfl (same .cg)),
    h.proof.move (same_point (Column.usable ready hi .pg).valid rfl (same .pg)),
    (scalar_same (Column.usable ready hi .zs).valid rfl (same .zs)).trans h.z,
    (scalar_same (Column.usable ready hi .ys).valid rfl (same .ys)).trans h.y⟩

#print axioms Column.usable
#print axioms Column.apart
#print axioms Column.early
#print axioms Column.point_output
#print axioms Column.scalar_output
#print axioms Column.proof_slot
#print axioms Stored.keep
end Crypto.Kzg.VerifyBlobKzgProofBatch
