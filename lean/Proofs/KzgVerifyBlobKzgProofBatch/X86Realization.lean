import Proofs.KzgVerifyBlobKzgProofBatch.X86Invocation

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

theorem liveExecutions (one : Validation.Plan parent p rom l v time s)
    (two : Validation.Plan parent p rom l v time t)
    (links : (l.buffers v).Valid v → Links parent p v (l.buffers v))
    (left : Memory (records p parent) s) (right : Memory (records p parent) t)
    (same : s.regs.get .rsp = t.regs.get .rsp)
    (ptr : p.stack = (frame s).child) :
    ∃ tr u z, Execution parent p rom l v time s tr u ∧ Execution parent p rom l v time t tr z ∧
      u.ms = none ∧ z.ms = none := by
  by_cases valid : (l.buffers v).Valid v
  · obtain ⟨tr,u,z,h,k⟩ := executions one two links left right same ptr
    exact ⟨tr,u,z,h,k,journeyLive valid h.serial.run,journeyLive valid k.serial.run⟩
  have h := one.stages.challenge.validation
  have k := two.stages.challenge.validation
  rcases screen (child := (Callee (records p parent))) h.setup k.setup left right same with
    ⟨e,u,z,a,b⟩ | ⟨e,a,_⟩
  · exact ⟨.early e,u,z,⟨(h.short a.result).complete,a.flow⟩,⟨(k.short b.result).complete,b.flow⟩,
      a.result.restored.live,b.result.restored.live⟩
  exact absurd a.launched.valid valid

#print axioms liveExecutions

variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment) {tr : Journey.Trace}
    (h : Execution c.info.scope c.info.context c.info.rom c.info.layout c.info.arg 0
      c.cpu tr t) (live : t.ms = none) :
    ∃ out, c.Run env tr.observations out ∧ c.Result out ∧ Permits c.info.scope tr.observations := by
  have plan := c.entry.plan.stages.challenge
  have valid := plan.validation.setup.space.valid
  obtain ⟨m,walk,cells⟩ := h.flow.run env 0 c.cpu.mem (.refl _ _)
  exact ⟨_,walk,⟨publish h.serial valid plan.held m cells,live,h.flow.fixed⟩,h.flow.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ Permits c.info.scope log ∧ Permits d.info.scope log := by
  cases c with
  | mk i s p =>
    cases d with
    | mk j t q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,u,z,h,k,live,alive⟩ := liveExecutions p.plan q.plan p.links p.memory q.memory
        same.2.1 p.stack
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,s,p⟩ left h live
      obtain ⟨y,path,ok,held⟩ := Call.realize ⟨i,t,q⟩ right k alive
      exact ⟨o,y,xs.observations,h.serial.observed.2,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
