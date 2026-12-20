import Proofs.KzgVerifyBlobKzgProofBatch.X86ReturnWords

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

open Crypto.X86_64 (savedReg)

theorem Run.reloaded (h : Run ctx v (l.buffers v) i s trace t k)
    (pointer : ctx.stack = (frame entry).child) (stack : s.regs.get .rsp = ctx.stack + 8#64)
    (pre : Rows v (l.scratch v) (Crypto.X86_64.byteView s.mem) i a) (halt : k ≠ none) : Epilogue.Reload entry t := by
  induction h generalizing a with
  | stop done guard => exact absurd rfl halt
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure ctx.adx exit.profile ctx.base ctx.auth u exit.pc exit.image exit.entry exit.live raw exit.grants exit.target exit.ret
    obtain ⟨_,_,_,_,stackOut,pc,mem,regs⟩ := run
    have atExit := turn.stack stack
    rw [pointer] at atExit
    have base : u.regs.get .rsp + 104#64 = entry.regs.get .rsp - 48#64 := by
      rw [atExit]
      change entry.regs.get .rsp - 152#64 - 8#64 + 8#64 + 104#64 = _
      bv_omega
    refine ⟨?_,?_,?_⟩
    · rw [stackOut,base]
      bv_omega
    · rw [pc,mem,base,BitVec.sub_add_cancel]
    · intro j
      rw [regs,mem,base]
  | more turn ok gate jump valid free rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump valid free
    exact ih ((jump.state turn.lt).2.1.trans ((gateStack _ _ _).trans (turn.stack stack))) after halt

theorem Run.rejected (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace t (some check))
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) (slot : Caller.ReturnSlot l v (frame entry)) :
    reference v = (t.regs.get .rax,none) ∧ Epilogue.Restores entry t ∧
    Caller.Contents l v (Crypto.X86_64.byteView t.mem) ∧
    Crypto.BlsMillerLoop.Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView t.mem) l.out := by
  obtain ⟨code,ref⟩ := run.from_start start.valid
  obtain ⟨held,inputs,output⟩ := run.caller h start ptr
  have restore := run.reloaded ptr (first_stack start ptr) start.valid.start (by simp)
  exact ⟨by rw [code]; exact ref,restore.unpublished h.space held slot,inputs,output⟩

#print axioms Run.reloaded
#print axioms Run.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
