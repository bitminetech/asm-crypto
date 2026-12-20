import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnWords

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

open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot_mem frameSlot_index)

theorem Run.reloaded (h : Run ctx v (l.buffers v) i s trace t k)
    (pointer : ctx.stack = (frame entry).child) (stack : s.reg 2 = ctx.stack)
    (pre : Rows v (l.scratch v) s.mem i a) (halt : k ≠ none) : Epilogue.Reload entry t := by
  induction h generalizing a with
  | stop done guard => exact absurd rfl halt
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure exit.profile ctx.base u exit.pc exit.code exit.entry raw exit.grants
    obtain ⟨_,_,stackOut,pc,mem,regs⟩ := run
    have atExit := turn.stack stack
    rw [pointer] at atExit
    have pos : u.reg 2 = entry.reg 2 - 160#64 := by
      rw [atExit]
      change entry.reg 2 - 160#64 - 0#64 = _
      bv_omega
    have base : u.reg 2 + 48#64 = entry.reg 2 - 112#64 := by rw [pos]; bv_omega
    refine ⟨?_,?_,?_⟩
    · rw [stackOut,pos,BitVec.sub_add_cancel]
    · rw [pc,mem,base]
    · intro j
      have eq := regs _ (frameSlot_mem j)
      rw [frameSlotAddress,savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc] at eq
      have first : u.reg 2#5 + BitVec.ofNat 64 48 = entry.reg 2 - 112#64 := base
      rw [first] at eq
      rw [mem]
      exact eq
  | more turn ok gate jump rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump
    exact ih ((jump.state turn.lt).2.1.trans ((gateStack _ _ _).trans (turn.stack stack))) after halt

theorem Run.rejected (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace t (some check))
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) :
    reference v = (t.reg 10,none) ∧ Epilogue.Restores entry t ∧
    Caller.Contents l v t.mem ∧
    Crypto.BlsMillerLoop.Unchanged entry.mem t.mem l.out := by
  obtain ⟨code,ref⟩ := run.from_start start.valid
  obtain ⟨held,inputs,output⟩ := run.caller h start ptr
  have restore := run.reloaded ptr (first_stack start ptr) start.valid.start (by simp)
  exact ⟨by change t.reg 10 = check.code at code; rw [code]; exact ref,restore.unpublished h.space held,inputs,output⟩

#print axioms Run.reloaded
#print axioms Run.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
