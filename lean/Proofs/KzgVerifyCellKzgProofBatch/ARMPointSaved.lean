import Proofs.KzgVerifyCellKzgProofBatch.ARMPointImpact
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowSaved

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 (State RegFile)

variable {r : PointRow} {c : Context} {s u : State}

private theorem child (res : Crypto.KzgValidateG1.ARM64.SerialResult s u) (live : s.status = .Running) :
    Entrance.Arrays.Keep s u ∧ u.readReg64 .x27 = s.readReg64 .x27 ∧ u.readReg64 .x28 = s.readReg64 .x28 := by
  exact ⟨⟨res.sp,res.saved 2,
    res.saved 3,
    res.saved 4,
    res.saved 5,
    res.saved 6,
    res.saved 7,
    res.saved 8,
    res.saved 9,res.live.trans live.symm⟩,
    res.saved 10,res.saved 11⟩

private theorem entered (s : State) (r : Rows) (b : BitVec 64) :
    let t := Calls.entered (call r) b s
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  simp (config := {decide := true}) [Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

theorem Segment.saved {args body} (walk : Segment r c s args body u) (h : Start r c s) :
    Entrance.Arrays.Keep s u ∧ u.readReg64 .x27 = s.readReg64 .x27 ∧
      (r.proof = false → u.readReg64 .x28 = r.source.base) := by
  obtain ⟨keep,counter,point⟩ := child walk.result h.enter.1.live
  obtain ⟨a,b⟩ := entered (prepared (row r) s) (row r) c.base
  obtain ⟨_,_,_,_,_,_,_,count,src⟩ := arguments (row r) s h.body.reads
  have pre := preserved (row r) s h.body.reads
  exact ⟨pre.trans ((entered_keep _ (row r) c.base).trans keep),counter.trans (a.trans count),
    fun tag => point.trans (b.trans ((src (by simp [row,tag])).trans h.source))⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
