import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightEnter

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure ExitAccess (ctx : Context) (p : Bool) (s : CPU) : Prop extends Records.Installed ctx s where
  reload : p = false → Crypto.AES128CTR.RISCV64.DataGrants reload s
  after : Records.Installed ctx (resume p s)
  counter : Loops.Counter (loop p) (resume p s)

theorem returning (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (valid : (l.buffers v).Valid v) (pos : s.pc = link ctx p)
    (row : (Loops.index (loop p) s).toNat = i) (a : ExitAccess ctx p s) :
    Exit ctx (l.scratch v) v.blobs.size i p s := by
  have count := d.count space valid
  have slot := d.slot space 40 (by decide)
  refine ⟨?_,⟨a.profile,?_,?_,?_,a.after.code,a.after.entry,a.counter⟩,?_,?_⟩
  · intro eq
    subst p
    exact ⟨a.profile,pos,a.code,a.entry,a.reload rfl⟩
  · cases p
    · rw [resumeFalse]
      change s.pc + 2#64 = _
      rw [pos,link,Dispatch.link,BitVec.add_assoc]
      rfl
    · exact pos
  · cases p
    · rw [resumeFalse]
      simpa (config := {decide := true}) [CPU.put,CPU.reg,Loops.index] using row
    · exact row
  · cases p
    · rw [resumeFalse]
      simpa (config := {decide := true}) [CPU.put,CPU.reg] using count
    · exact count
  · rw [(resume_state p s).1]
    exact slot.1
  · rw [(resume_state p s).1]
    exact slot.2

theorem Position.exit (d : Position ctx l v caller p i s) (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) (h : Site ctx (l.scratch v) v.blobs.size i p (tested p s))
    (a : ExitAccess ctx p (Multiply.out h.call.cpu)) :
    Exit ctx (l.scratch v) v.blobs.size i p (Multiply.out h.call.cpu) := by
  have m : Movement ctx l v caller s (tested p s) := testMovement g
  have now := d.toCurrent.advance m space held
  have b := h.movement now space held valid lt
  have back := Crypto.Kzg.BatchInverse.RISCV64.Multiply.returned h.call
  refine returning (now.advance b space held) space valid (back.pc.trans h.enter.2.1) ?_ a
  have same := now.localWord space b.stable ((h.effect now space valid lt).locals space) 40 (by decide)
  have eq : Loops.index (loop p) (Multiply.out h.call.cpu) = Loops.index (loop p) (tested p s) := by
    cases p
    · exact same
    · exact h.registers.index
  exact (congrArg BitVec.toNat (eq.trans g.state.2.2.2.2)).trans d.index

#print axioms returning
#print axioms Position.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
