import Proofs.KzgVerifyBlobKzgProofBatch.X86Callee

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

theorem initial {tr : Initial.Trace} {k : Option Check}
    (links : Links parent p v w) (valid : w.Valid v) (g : Rights (records p parent) s)
    (run : Initial.Run parent p v w time s tr t k) :
    Flow (records p parent) (Callee (records p parent)) s tr.observations t := by
  cases run with
  | rejected checked _ =>
    exact validation Callee.hasDecoder Callee.hasComputing links.rows checked valid.start g
  | accepted checked _ _ challenge =>
    have firstRun := validation Callee.hasDecoder Callee.hasComputing links.rows
      checked valid.start g
    exact firstRun.append (randomRound Callee.hasEncoding Callee.hasRandomizing firstRun.next challenge)

theorem interior {tr : Interior.Trace}
    (links : Links parent p v w) (valid : w.Valid v) (g : Rights (records p parent) s)
    (run : Interior.Run parent p rom v w cfg out time s tr t) :
    Flow (records p parent) (Callee (records p parent)) s tr.observations t := by
  cases run with
  | rejected path =>
    cases path with
    | rejected start => exact initial links valid g start
  | checked path exit =>
    cases path with
    | checked start _ check =>
      have head := initial links valid g start
      have body := finishBatch links valid head.next exit check
      simpa only [Interior.Trace.observations,Pipeline.Trace.observations,List.append_assoc] using
        head.append body

theorem journey {tr : Journey.Trace}
    (links : Links parent p v w) (valid : w.Valid v) (g : Rights (records p parent) s)
    (run : Journey.Run parent p rom v w cfg out time s tr t) :
    Flow (records p parent) (Callee (records p parent)) s tr.observations t := by
  cases run with
  | early path => exact .wrapper g path.path
  | full route rest =>
    have front := Flow.wrapper (child := (Callee (records p parent))) g route.1
    exact front.append (interior links valid front.next rest)

structure Execution (parent : BorrowScope) (p : Validation.Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (s : Cpu) (tr : Journey.Trace) (t : Cpu) : Prop where
  serial : Validation.Complete parent p rom l v time s tr t
  flow : Flow (records p parent) (Callee (records p parent)) s tr.observations t

theorem executions (one : Validation.Plan parent p rom l v time s)
    (two : Validation.Plan parent p rom l v time t)
    (links : (l.buffers v).Valid v → Links parent p v (l.buffers v))
    (left : Memory (records p parent) s) (right : Memory (records p parent) t)
    (same : s.regs.get .rsp = t.regs.get .rsp)
    (ptr : p.stack = (frame s).child) :
    ∃ tr u z, Execution parent p rom l v time s tr u ∧ Execution parent p rom l v time t tr z := by
  have h := one.stages.challenge.validation
  have k := two.stages.challenge.validation
  rcases screen (child := (Callee (records p parent))) h.setup k.setup left right same with
    ⟨e,u,z,a,b⟩ | ⟨e,a,_⟩
  · exact ⟨.early e,u,z,⟨(h.short a.result).complete,a.flow⟩,⟨(k.short b.result).complete,b.flow⟩⟩
  have valid := a.launched.valid
  obtain ⟨xs,i,j,r,q⟩ := one.pair two same ptr
  exact ⟨xs,i,j,⟨r,journey (links valid) valid (left.rights h.setup) r.run⟩,
    ⟨q,journey (links valid) valid (right.rights k.setup) q.run⟩⟩

#print axioms initial
#print axioms interior
#print axioms journey
#print axioms executions
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
