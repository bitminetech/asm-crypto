import Proofs.KzgVerifyCellKzgProofBatch.X86PointSite

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86

def row (r : PointRow) : Rows := if r.proof then .proofs else .commitments

def launch (r : PointRow) (c : Context) (s : Cpu) := launched c (row r) s

structure Start (r : PointRow) (c : Context) (s : Cpu) : Prop where
  body : Body c (row r) s
  source : input s (row r) = r.source.base
  dest : output s (row r) = r.output.base
  frame : Frame r (s.regs.get .rsp - 8#64)

variable {r : PointRow} {c : Context} {s : Cpu}

theorem dispatch (r : PointRow) (b : BitVec 64) :
    CellRoutine.target (call (row r)) b = target b ∧
    CellRoutine.link 5 (call (row r)) b = link r b := by
  cases h : r.proof <;> simp [row,h,call,CellRoutine.target,CellRoutine.link,link,target] <;> bv_omega

theorem Start.enter (h : Start r c s) :
    let u := launch r c s
    Entry r c.base u ∧ u.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    u.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (link r c.base) := by
  obtain ⟨inp,out,_,_,sp,mem,live⟩ := arguments (row r) s h.body.live
  have ne : row r ≠ .cells := by unfold row; split <;> decide
  rw [if_neg ne,h.dest] at out
  rw [h.source] at inp
  obtain ⟨dest,ret⟩ := dispatch r c.base
  have stack : (launch r c s).regs.get .rsp = s.regs.get .rsp - 8#64 := by
    change (prepared (row r) s).regs.get .rsp - 8#64 = _
    rw [h.body.stack]
  refine ⟨⟨dest,?_,inp,out,?_,live⟩,stack,?_⟩
  · change ((prepared (row r) s).mem.writeSize .q ((prepared (row r) s).regs.get .rsp - 8#64) _).readSize .q ((prepared (row r) s).regs.get .rsp - 8#64) = _
    rw [Crypto.X86_64.read64_write64,ret]
  · rw [stack]
    exact h.frame
  · change (prepared (row r) s).mem.writeSize .q ((prepared (row r) s).regs.get .rsp - 8#64) _ = _
    rw [h.body.stack,ret]
    change (prepared (row r) s).mem = s.mem at mem
    rw [mem]

#print axioms dispatch
#print axioms Start.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
