import Proofs.KzgVerifyBlobKzgProof.Frame
import Proofs.KzgEvaluate.Request

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Within aligned_plus flip)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.VerifyImpl (Slot)

def Layout.poly (l : Layout) : Region := ⟨l.work + 8#64,131072⟩
def Layout.temp (l : Layout) : Region := ⟨l.work + BitVec.ofNat 64 138248,393216⟩
def Layout.eval (l : Layout) : Evaluate.Request :=
  ⟨l.worker.z,l.poly.base,l.temp.base,l.worker.y⟩

variable {l : Layout} {v : Input}

structure Workspace (l : Layout) (v : Input) : Prop where
  valid : Valid l v
  room : required ≤ v.capacity

theorem polyFits (l : Layout) (ok : required ≤ v.capacity) : 8 + 131072 ≤ (l.scratch v).bytes :=
  Nat.le_trans (by decide +kernel : 8 + 131072 ≤ required) ok

theorem tempFits (l : Layout) (ok : required ≤ v.capacity) : 138248 + 393216 ≤ (l.scratch v).bytes :=
  Nat.le_trans (by decide +kernel : 138248 + 393216 ≤ required) ok



theorem Workspace.poly (h : Workspace l v) : l.poly.Valid :=
  regionSlice_valid (l.scratch v) 8 131072 h.valid.storage (polyFits l h.room)

theorem Workspace.temp (h : Workspace l v) : l.temp.Valid :=
  regionSlice_valid (l.scratch v) 138248 393216 h.valid.storage (tempFits l h.room)

theorem Workspace.poly_in (h : Workspace l v) : Within l.poly (l.scratch v) :=
  regionSlice_inside (l.scratch v) 8 131072 h.valid.storage (polyFits l h.room)

theorem Workspace.temp_in (h : Workspace l v) : Within l.temp (l.scratch v) :=
  regionSlice_inside (l.scratch v) 138248 393216 h.valid.storage (tempFits l h.room)

theorem Workspace.poly_worker (h : Workspace l v) : l.poly.Disjoint l.worker.state :=
  regionSlices_disjoint (l.scratch v) 8 131072 131080 5864 h.valid.storage (by decide +kernel) (worker_fits l h.room)

theorem Workspace.worker_temp (h : Workspace l v) : l.worker.state.Disjoint l.temp :=
  regionSlices_disjoint (l.scratch v) 131080 5864 138248 393216 h.valid.storage (show 131080 + 5864 ≤ 138248 by decide +kernel) (tempFits l h.room)

theorem Workspace.poly_temp (h : Workspace l v) : l.poly.Disjoint l.temp :=
  regionSlices_disjoint (l.scratch v) 8 131072 138248 393216 h.valid.storage (by decide +kernel) (tempFits l h.room)

theorem Workspace.header_poly (h : Workspace l v) : l.header.Disjoint l.poly := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,regionSlice,Layout.scratch]
  rw [eq]
  exact regionSlices_disjoint (l.scratch v) 0 8 8 131072 h.valid.storage (by decide) (polyFits l h.room)

theorem Workspace.header_temp (h : Workspace l v) : l.header.Disjoint l.temp := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,regionSlice,Layout.scratch]
  rw [eq]
  exact regionSlices_disjoint (l.scratch v) 0 8 138248 393216 h.valid.storage (by decide +kernel) (tempFits l h.room)

theorem Workspace.worker (h : Workspace l v) : l.worker.Valid := h.valid.worker h.room

theorem point (l : Layout) : l.eval.point = l.worker.slot .z := (l.worker.at_slot .z).symm
theorem dest (l : Layout) : l.eval.dest = l.worker.slot .y := (l.worker.at_slot .y).symm

theorem Workspace.aligned (h : Workspace l v) : l.eval.Aligned :=
  ⟨h.worker.aligned .z,aligned_plus (n := 8) h.valid.scratchAligned (by decide),
    aligned_plus (a := l.work) (n := 138248) h.valid.scratchAligned (by decide +kernel),h.worker.aligned .y⟩

theorem Workspace.eval (h : Workspace l v) : l.eval.Valid := by
  have zt : l.eval.point.Disjoint l.temp := by
    rw [point]
    exact disjoint_subsets h.worker_temp (h.worker.inside .z) (fun _ a => a)
  have ty : l.temp.Disjoint l.eval.dest := by
    rw [dest]
    exact flip (disjoint_subsets h.worker_temp (h.worker.inside .y) (fun _ a => a))
  have py : l.poly.Disjoint l.eval.dest := by
    rw [dest]
    exact disjoint_subsets h.poly_worker (fun _ a => a) (h.worker.inside .y)
  have zy : l.eval.point.Disjoint l.eval.dest := by
    rw [point,dest]
    exact h.worker.distinct (by decide)
  refine ⟨h.worker.extent .z,h.poly,h.temp,h.worker.extent .y,?_,ty⟩
  rintro p (z|x) (t|y)
  · exact zt p ⟨z,t⟩
  · exact zy p ⟨z,y⟩
  · exact h.poly_temp p ⟨x,t⟩
  · exact py p ⟨x,y⟩

#print axioms polyFits
#print axioms tempFits
#print axioms Workspace.poly
#print axioms Workspace.temp
#print axioms Workspace.poly_in
#print axioms Workspace.temp_in
#print axioms Workspace.poly_worker
#print axioms Workspace.worker_temp
#print axioms Workspace.poly_temp
#print axioms Workspace.header_poly
#print axioms Workspace.header_temp
#print axioms Workspace.worker
#print axioms point
#print axioms dest
#print axioms Workspace.aligned
#print axioms Workspace.eval

end Crypto.Kzg.VerifyBlobKzgProof
