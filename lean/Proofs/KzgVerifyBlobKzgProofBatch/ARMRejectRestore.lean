import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnWords

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Crypto.Kzg.BatchImages.ARM64 (frameBase)

theorem Run.reloaded (h : Run ctx v (l.buffers v) i s trace t k)
    (pointer : ctx.stack = (frame entry).child) (stack : s.sp = ctx.stack)
    (pre : Rows v (l.scratch v) s.mem i a) (halt : k ≠ none) : Epilogue.Reload entry t := by
  induction h generalizing a with
  | stop done guard => exact absurd rfl halt
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure exit.profile ctx.base u exit.pc exit.code exit.live raw exit.stack.1 exit.stack.2
    obtain ⟨_,_,_,stackOut,pc,mem,regs⟩ := run
    have atExit := turn.stack stack
    rw [pointer] at atExit
    have base : frameBase .blob u = entry.sp - 96#64 := by
      change u.sp + 80#64 = entry.sp - 96#64
      rw [atExit]
      change entry.sp - 176#64 - 0#64 + 80#64 = _
      bv_omega
    refine ⟨?_,?_,?_⟩
    · rw [stackOut,base,BitVec.sub_add_cancel]
    · rw [pc,mem,base]
    · intro j
      rw [regs,mem,base]
  | more turn ok gate jump rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump
    exact ih ((jump.state turn.lt).2.1.trans ((gateStack _ _ _).trans (turn.stack stack))) after halt

theorem Run.rejected (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace t (some check))
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) :
    reference v = (t.readReg64 .x0,none) ∧ Epilogue.Restores entry t ∧
    Caller.Contents l v t.mem ∧
    Crypto.BlsMillerLoop.Unchanged entry.mem t.mem l.out := by
  obtain ⟨code,ref⟩ := run.from_start start.valid
  obtain ⟨held,inputs,output⟩ := run.caller h start ptr
  have restore := run.reloaded ptr (first_stack start ptr) start.valid.start (by simp)
  exact ⟨by rw [code]; exact ref,restore.unpublished h.space held,inputs,output⟩

#print axioms Run.reloaded
#print axioms Run.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
