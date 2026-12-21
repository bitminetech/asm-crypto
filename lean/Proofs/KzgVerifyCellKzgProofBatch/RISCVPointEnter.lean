import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointSite

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)

def row (r : PointRow) : Rows := if r.proof then .proofs else .commitments

def launch (r : PointRow) (c : Context) (s : CPU) := launched c (row r) s

structure Start (r : PointRow) (c : Context) (s : CPU) : Prop where
  body : Body c (row r) s
  source : input s (row r) = r.source.base
  dest : output s (row r) = r.output.base
  frame : Frame r (s.reg 2)

variable {r : PointRow} {c : Context} {s : CPU}

theorem dispatch (r : PointRow) (b : BitVec 64) :
    CellRoutine.target (call (row r)) b = target b ∧
    CellRoutine.link 4 (call (row r)) b = link r b := by
  cases h : r.proof <;> simp [row,h,call,CellRoutine.target,CellRoutine.link,link,target] <;> bv_omega

private theorem fields (c : CellRoutine.Call) (b : BitVec 64) (t : CPU) :
    let u := Calls.entered c b t
    u.pc = CellRoutine.target c b ∧ u.mem = t.mem ∧ u.reg 1 = CellRoutine.link 4 c b ∧
    u.reg 2 = t.reg 2 ∧ u.reg 10 = t.reg 10 ∧ u.reg 11 = t.reg 11 := by
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]

theorem Start.enter (h : Start r c s) :
    let u := launch r c s
    Entry r c.base u ∧ u.reg 2 = s.reg 2 ∧
    u.mem = s.mem := by
  obtain ⟨inp,out,_,_,sp,mem,_,_⟩ := arguments (row r) s
  have ne : row r ≠ .cells := by unfold row; split <;> decide
  rw [if_neg ne,h.dest] at out
  rw [h.source] at inp
  obtain ⟨dest,ret⟩ := dispatch r c.base
  have fields := fields (call (row r)) c.base (prepared (row r) s)
  obtain ⟨_,_,ra,stk,i,o⟩ := fields
  have stack := stk.trans sp
  refine ⟨⟨dest,ra.trans ret,i.trans inp,o.trans out,?_⟩,stack,mem⟩
  exact stack.symm ▸ h.frame

#print axioms dispatch
#print axioms Start.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
