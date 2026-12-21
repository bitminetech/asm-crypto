import Proofs.KzgVerifyBlobKzgProofBatch.ARMNativeSerial

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Initial (records)
open Initialize (frame first)
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}

open Crypto.BlsMillerLoop (Unchanged)

structure Post (parent : BorrowScope) (l : Caller.Layout) (v : Input) (s t : State) : Prop where
  answer : Interior.Answer v l.valid t
  restore : Epilogue.Restores s t
  inputs : Caller.Contents l v t.mem
  rollback : (reference v).2 = none → Unchanged s.mem t.mem l.out
  boundary : Caller.Boundary parent l v (frame s) s.mem t.mem

theorem publish {xs : Journey.Trace} (h : Validation.Complete parent p rom l v time s xs t)
    (valid : Caller.Valid l v) (held : Caller.Borrow parent l v (frame s))
    (regs : CPUProjection t = CPUProjection u) (same : SameCellsOn parent.protected t.mem u.mem) :
    Post parent l v s u := by
  have cells (q : Address) (hq : parent.protected q) := (same q hq).symm
  have reg (j : Arm64.Reg) : u.readReg64 j = t.readReg64 j := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 j) regs).symm
  have result : Unchanged t.mem u.mem l.out := fun q hit => cells q (held.output q hit)
  refine ⟨⟨(reg _).trans h.answer.1,?_⟩,?_,?_,(fun bad => (h.rollback bad).trans result),
    h.boundary.transport valid held cells⟩
  · intro b ok
    exact (Crypto.BlsPairingCheck.keep_word result valid.out).trans (h.answer.2 b ok)
  · exact ⟨(congrArg Arm64.State.sp regs).symm.trans h.restore.stack,
      (congrArg Arm64.State.pc regs).symm.trans h.restore.pc,
      fun j => (reg _).trans (h.restore.regs j)⟩
  · exact h.inputs.keep valid (fun i q hit => cells q (held.inputs i q hit))
      (fun q hit => cells q (held.scratch q (valid.header_in q hit)))

#print axioms publish
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
