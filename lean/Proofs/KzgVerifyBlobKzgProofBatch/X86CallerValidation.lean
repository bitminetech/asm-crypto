import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerKey

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

theorem first_stack (launch : Launch env l v entry) (ptr : ctx.stack = (frame entry).child) :
    (Initialize.first entry).regs.get .rsp = ctx.stack + 8#64 := by
  rw [launch.stack,ptr]
  change (frame entry).body = (frame entry).body - 8#64 + 8#64
  rw [BitVec.sub_add_cancel]

theorem Reached.effect (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) : Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) (Crypto.X86_64.byteView s.mem) := by
  induction past with
  | first => exact start.writes
  | @step i s row u past turn ok resume ih =>
    have stack := past.stack (first_stack start ptr)
    have body := (turn.effect h.space stack ptr).unpublished h.space (Initialize.split h.space.room)
    have nextSp : (next .proof ctx.base u).regs.get .rsp = ctx.stack + 8#64 :=
      (gateStack _ _ _).trans (turn.stack stack)
    have back := jumpEffect (entry := entry) (l := l) (ctx := ctx) (v := v) resume.jump h.space nextSp ptr resume.valid
    rw [(resume.gate.run ok).2.2] at back
    exact (ih.trans body).trans back

theorem Reached.contents (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) : Caller.Contents l v (Crypto.X86_64.byteView s.mem) :=
  (past.effect h start ptr).inputs h.space (Initialize.saveInputs h.space h.inputs)

theorem Run.caller (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace t k)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) :
    Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) (Crypto.X86_64.byteView t.mem) ∧
    Caller.Contents l v (Crypto.X86_64.byteView t.mem) ∧
    Crypto.BlsMillerLoop.Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView t.mem) l.out := by
  have effect := start.writes.trans (run.effect h.space ptr (first_stack start ptr) start.valid.start)
  have before : Crypto.BlsMillerLoop.Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) l.out := by
    have b := Initialize.split h.space.room
    exact fun q hit => (Initialize.saved (s := entry)).outside b.savedValid q
      (fun bad => h.space.out q ⟨b.savedIn q bad,hit⟩)
  exact ⟨effect,effect.inputs h.space (Initialize.saveInputs h.space h.inputs),
    before.trans (effect.rollback h.space)⟩

#print axioms first_stack
#print axioms Reached.effect
#print axioms Reached.contents
#print axioms Run.caller
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
