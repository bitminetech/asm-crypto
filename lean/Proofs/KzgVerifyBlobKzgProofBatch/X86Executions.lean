import Proofs.KzgVerifyBlobKzgProofBatch.X86NativeSerial

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Initial (records)
open Initialize (frame first)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}

open Crypto.BlsMillerLoop (Unchanged)
open Crypto.X86_64 (byteView)
structure Post (parent : BorrowScope) (l : Caller.Layout) (v : Input) (s t : Cpu) : Prop where
  answer : Interior.Answer v l.valid t
  restore : Epilogue.Restores s t
  inputs : Caller.Contents l v (Crypto.X86_64.byteView t.mem)
  rollback : (reference v).2 = none → Unchanged (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) l.out
  boundary : Caller.Boundary parent l v (frame s) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem)

theorem publish {xs : Journey.Trace} (h : Validation.Complete parent p rom l v time s xs t)
    (valid : Caller.Valid l v) (held : Caller.Borrow parent l v (frame s))
    (mem : Mem) (same : KeepsBorrowed parent t.mem.read mem.read) :
    Post parent l v s {t with mem := mem} := by
  let u := {t with mem := mem}
  have cells (q : Address) (hq : parent.protected q) : (byteView u.mem).cells q = (byteView t.mem).cells q := by
    simp only [u,byteView,Arm64.Memory.ofFn,same q hq]
  have result : Unchanged (Crypto.X86_64.byteView t.mem) (Crypto.X86_64.byteView u.mem) l.out := fun q hit => cells q (held.output q hit)
  refine ⟨⟨h.answer.1,?_⟩,?_,?_,(fun bad => (h.rollback bad).trans result),
    h.boundary.transport valid held cells⟩
  · intro b ok
    exact (Crypto.BlsPairingCheck.keep_word result valid.out).trans (h.answer.2 b ok)
  · exact ⟨h.restore.stack,h.restore.pc,h.restore.regs⟩
  · exact h.inputs.keep valid (fun i q hit => cells q (held.inputs i q hit))
      (fun q hit => cells q (held.scratch q (valid.header_in q hit)))

#print axioms publish
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
