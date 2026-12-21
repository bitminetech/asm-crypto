import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallee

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

structure Execution (parent : BorrowScope) (p : Validation.Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (env : Ambient parent) (tick : Nat)
    (m : Machine) (s x : CPU) (tr : Journey.Trace) (n : Machine) (t y : CPU) : Prop where
  serial : Validation.Complete parent p rom l v time s tr t
  visit : Visit (records p parent) (Callee (records p parent)) env tick m s x tr.observations n t y

structure Seeded (parent : BorrowScope) (p : Validation.Context) (l : Caller.Layout)
    (v : Input) (time : Nat) (env : Ambient parent) (tick : Nat) (m : Machine) (s x : CPU)
    (e : Events) (log : Initial.Trace) (a : Batch) (n : Machine) (t y : CPU) : Prop where
  seed : Validation.ToSeed parent p l v time s e log a t
  visit : Visit (records p parent) (Callee (records p parent)) env tick m s x
    (nativeEvents e ++ log.observations) n t y

theorem seeded {h : RandomStage.Trace}
    (plan : Validation.TranscriptPlan parent ticks p l v time s)
    (ptr : p.stack = (frame s).child)
    (data : Validation.ToRows parent p l v s ops tr t)
    (rows : Rows v (l.scratch v) t.mem v.blobs.size a)
    (ref : reference v = (0,some (verdict v.setup a)))
    (path : Visit (records p parent) (Callee (records p parent)) env tick m s x
      (nativeEvents ops ++ tr.observations) n t y)
    (run : RandomStage.Run (records p parent) (l.buffers v) v a (time + ops.length + tr.steps) t h u) :
    ∃ d z, Seeded parent p l v time env tick m s x ops (.accepted tr h) a d u z := by
  have flow := randomRound Callee.hasEncoding Callee.hasRandomizing path.rights run
  obtain ⟨d,z,done⟩ := path.follow flow
  refine ⟨d,z,plan.finish data ptr rows ref run,?_⟩
  simpa only [Initial.Trace.observations,List.append_assoc] using done

theorem executed {log : Initial.Trace} {check : Decision.Trace}
    (plan : Validation.Plan parent ticks p rom l v time s)
    (ptr : p.stack = (frame s).child)
    (links : Links parent p v (l.buffers v))
    (h : Seeded parent p l v time env tick m s x ops log a n t y)
    (run : Decision.Run (records p parent) rom v (l.scratch v) l.settings l.valid a t check u)
    (exit : Success.Start (records p parent) u) :
    ∃ d z, Execution parent p rom l v time env tick m s x
      (.full ops (.checked (.checked log check) (Success.log u))) d (Success.cpu u) z := by
  have flow := finishBatch links h.seed.valid h.visit.rights exit run
  obtain ⟨d,z,done⟩ := h.visit.follow flow
  have last := plan.stages.finish h.seed run
  refine ⟨d,z,last.complete plan.stages ptr exit,?_⟩
  simpa only [Journey.Trace.observations,Interior.Trace.observations,Pipeline.Trace.observations,
    List.append_assoc] using done

#print axioms seeded
#print axioms executed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
