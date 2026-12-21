import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointImpact
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowSaved

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)

variable {r : PointRow} {c : Context} {s u : CPU}

private theorem child {base : BitVec 64} (res : Crypto.KzgValidateG1.RISCV64.Result base s u) :
    Entrance.Arrays.Keep s u ∧ u.reg 25 = s.reg 25 ∧ u.reg 26 = s.reg 26 := by
  exact ⟨⟨res.stack,res.saved ⟨2,9#5⟩ (by decide),
    res.saved ⟨3,18#5⟩ (by decide),
    res.saved ⟨4,19#5⟩ (by decide),
    res.saved ⟨5,20#5⟩ (by decide),
    res.saved ⟨6,21#5⟩ (by decide),
    res.saved ⟨7,22#5⟩ (by decide),
    res.saved ⟨8,23#5⟩ (by decide),
    res.saved ⟨9,24#5⟩ (by decide)⟩,
    res.saved ⟨10,25#5⟩ (by decide),res.saved ⟨11,26#5⟩ (by decide)⟩

private theorem entered (s : CPU) (r : Rows) (b : BitVec 64) :
    let t := Calls.entered (call r) b s
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [Calls.entered,CPU.put,CPU.reg]

theorem Segment.saved {env m args body f} (walk : Segment r c s env m args body f u) (h : Start r c s) :
    Entrance.Arrays.Keep s u ∧ u.reg 25 = s.reg 25 ∧
      (r.proof = false → u.reg 26 = r.source.base) := by
  obtain ⟨keep,counter,point⟩ := child walk.callRun.value
  obtain ⟨a,b⟩ := entered (prepared (row r) s) (row r) c.base
  obtain ⟨_,_,_,_,_,_,count,src⟩ := arguments (row r) s
  have pre := preserved (row r) s
  exact ⟨pre.trans ((entered_keep _ (row r) c.base).trans keep),counter.trans (a.trans count),
    fun tag => point.trans (b.trans ((src (by simp [row,tag])).trans h.source))⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
