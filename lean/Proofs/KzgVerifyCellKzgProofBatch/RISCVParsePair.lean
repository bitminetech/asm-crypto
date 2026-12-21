import Proofs.KzgVerifyCellKzgProofBatch.RISCVParseEnter
import Proofs.KzgVerifyCellKzgProofBatch.ParseResult

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {k m : Nat}

theorem Start.bytes (h : Start c l v u s k m) (ok : Ready v)
    (data : l.Contents v s.mem) (lt : k < v.commitments.size) :
    inputVector (n := 64) (child c s).mem (make l v k).source.base =
      v.cells[k]'(lt.trans_eq ok.cells.symm) := by
  rw [h.enter.2.2,← CellRow.input_bytes data ok lt]
  rfl

theorem Start.answer (h : Start c l v u s k m) (ok : Ready v)
    (data : l.Contents v s.mem) (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    z.pc = c.base + 382#64 ∧
    CellRow.Parsed (make l v k) (v.cells[k]'(lt.trans_eq ok.cells.symm)) z.mem (z.reg 10#5) := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have eq : inputs p = fields (v.cells[k]'(lt.trans_eq ok.cells.symm)) := by
    unfold p
    rw [h.enter.1.inputs _ site,h.bytes ok data lt]
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  refine ⟨done.returned.trans h.enter.1.link,done.status.trans (congrArg BlobToPoly.status eq),?_⟩
  intro j hj
  have written : outputs p = writtenPrefix (fields (v.cells[k]'(lt.trans_eq ok.cells.symm))) :=
    congrArg writtenPrefix eq
  rw [← written] at hj ⊢
  rw [← dest]
  exact done.output.filled j hj

theorem Start.pair (h : Start c l v u s k m) (g : Start c l v w t k m)
    (ok : Ready v) (lt : k < v.commitments.size) (sp : s.reg 2 = t.reg 2)
    (left : l.Contents v s.mem) (right : l.Contents v t.mem)
    (site : CellVerifierSite (target c.base) (child c s)) (other : CellVerifierSite (target c.base) (child c t)) :
    ∃ args body x y, List.length args = (Entrance.Rows.args .cells).length + 1 ∧
      Path c s args (child c s) ∧ Path c t args (child c t) ∧
      SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) x body ∧
      SerialResult (g.enter.1.invoke (CellRow.make_valid g.space.valid ok lt) other) y body := by
  have top : (stack u).child = (stack w).child := by
    have b := h.bindings.sp.symm.trans (sp.trans g.bindings.sp)
    exact congrArg (fun p => p - 0#64) b
  have same := (h.bytes ok left lt).trans (g.bytes ok right lt).symm
  obtain ⟨args,first,second,len⟩ := h.body.paired g.body sp
  obtain ⟨x,y,body,a,b⟩ := h.enter.1.pair g.enter.1 (CellRow.make_valid h.space.valid ok lt)
    site other (h.enter.2.1.trans (top.trans g.enter.2.1.symm)) same
  exact ⟨args,body,x,y,len,first,second,a,b⟩

#print axioms Start.bytes
#print axioms Start.answer
#print axioms Start.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse
