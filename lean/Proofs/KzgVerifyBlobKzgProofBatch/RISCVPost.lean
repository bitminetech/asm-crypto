import Proofs.KzgVerifyBlobKzgProofBatch.RISCVExecutions

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Initial (records)
open Initialize (frame first)
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}
variable {ticks : Nat → Nat} {m n d : Machine} {x y z : CPU} {tick : Nat} {env : Ambient parent}
    {a : Batch} {entry other : CPU} {tr : Validation.Trace}

open Crypto.BlsMillerLoop (Unchanged)

structure Post (parent : BorrowScope) (l : Caller.Layout) (v : Input) (s t : CPU) : Prop where
  answer : Interior.Answer v l.valid t
  restore : Epilogue.Restores s t
  inputs : Caller.Contents l v t.mem
  rollback : (reference v).2 = none → Unchanged s.mem t.mem l.out
  boundary : Caller.Boundary parent l v (frame s) s.mem t.mem

theorem publish {xs : Journey.Trace} (h : Validation.Complete parent p rom l v time s xs t)
    (valid : Caller.Valid l v) (held : Caller.Borrow parent l v (frame s))
    (regs : Crypto.RISCV64.BorrowAgreement parent.protected t u) :
    Post parent l v s u := by
  have cells (q : Address) (hq : parent.protected q) := (regs.memory q hq).symm
  have reg (j : Crypto.RISCV64.Reg) : u.reg j = t.reg j := by simp only [CPU.reg,regs.registers]
  have result : Unchanged t.mem u.mem l.out := fun q hit => cells q (held.output q hit)
  refine ⟨⟨(reg _).trans h.answer.1,?_⟩,?_,?_,(fun bad => (h.rollback bad).trans result),
    h.boundary.transport valid held cells⟩
  · intro b ok
    exact (Crypto.BlsPairingCheck.keep_word result valid.out).trans (h.answer.2 b ok)
  · exact ⟨(reg _).trans h.restore.stack,regs.pc.symm.trans h.restore.pc,
      fun j => (reg _).trans (h.restore.regs j)⟩
  · exact h.inputs.keep valid (fun i q hit => cells q (held.inputs i q hit))
      (fun q hit => cells q (held.scratch q (valid.header_in q hit)))

#print axioms publish
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
