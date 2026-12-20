import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerKey

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

theorem first_stack (launch : Launch env l v entry) (ptr : ctx.stack = (frame entry).child) :
    (Initialize.first entry).reg 2 = ctx.stack := by
  rw [launch.stack,ptr]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem Reached.effect (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) : Caller.Unpublished l v (frame entry) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) s.mem := by
  induction past with
  | first => exact start.writes
  | @step i s row u past turn ok resume ih =>
    have stack := past.stack (first_stack start ptr)
    have body := (turn.effect h.space stack ptr).unpublished h.space (Initialize.split h.space.room)
    have back := jumpEffect (entry := entry) (l := l) (ctx := ctx) (v := v) resume.jump
    rw [(resume.gate.run ok).2.2] at back
    exact (ih.trans body).trans back

theorem Reached.contents (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) : Caller.Contents l v s.mem :=
  (past.effect h start ptr).inputs h.space (Initialize.saveInputs h.space h.inputs)

theorem Run.caller (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace t k)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) :
    Caller.Unpublished l v (frame entry) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) t.mem ∧
    Caller.Contents l v t.mem ∧
    Crypto.BlsMillerLoop.Unchanged entry.mem t.mem l.out := by
  have effect := start.writes.trans (run.effect h.space ptr (first_stack start ptr) start.valid.start)
  have before : Crypto.BlsMillerLoop.Unchanged entry.mem (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) l.out := by
    have b := Initialize.split h.space.room
    exact fun q hit => (Initialize.saved (s := entry)).outside b.savedValid q
      (fun bad => h.space.out q ⟨b.savedIn q bad,hit⟩)
  exact ⟨effect,effect.inputs h.space (Initialize.saveInputs h.space h.inputs),
    before.trans (effect.rollback h.space)⟩

#print axioms first_stack
#print axioms Reached.effect
#print axioms Reached.contents
#print axioms Run.caller
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
