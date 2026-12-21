import Proofs.KzgVerifyCellKzgProofBatch.ARMPointSite

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 (State)

def row (r : PointRow) : Rows := if r.proof then .proofs else .commitments

def launch (r : PointRow) (c : Context) (s : State) := launched c (row r) s

structure Start (r : PointRow) (c : Context) (s : State) : Prop where
  body : Body c (row r) s
  source : input s (row r) = r.source.base
  dest : output s (row r) = r.output.base
  frame : Frame r (s.sp)

variable {r : PointRow} {c : Context} {s : State}

theorem dispatch (r : PointRow) (b : BitVec 64) :
    CellRoutine.target (call (row r)) b = target b ∧
    CellRoutine.link 4 (call (row r)) b = link r b := by
  cases h : r.proof <;> simp [row,h,call,CellRoutine.target,CellRoutine.link,link,target] <;> bv_omega

theorem Start.enter (h : Start r c s) :
    let u := launch r c s
    Entry r c.base u ∧ u.sp = s.sp ∧
    u.mem = s.mem := by
  obtain ⟨inp,out,_,_,sp,mem,live,_,_⟩ := arguments (row r) s h.body.reads
  have ne : row r ≠ .cells := by unfold row; split <;> decide
  rw [if_neg ne,h.dest] at out
  rw [h.source] at inp
  obtain ⟨dest,ret⟩ := dispatch r c.base
  have stack : (launch r c s).sp = s.sp := by
    exact sp
  refine ⟨⟨dest,?_,inp,out,?_,live.trans h.body.live⟩,stack,mem⟩
  · exact ret
  · rw [stack]
    exact h.frame

#print axioms dispatch
#print axioms Start.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
