import Proofs.KzgVerifyBlobKzgProofBatch.ARMInvocation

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

theorem liveExecutions (one : Validation.Plan parent p rom l v time s)
    (two : Validation.Plan parent p rom l v time t)
    (left : Memory (records p parent) s) (right : Memory (records p parent) t)
    (same : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr)
    (ptr : p.stack = (frame s).child) :
    ∃ tr u z, Execution parent p rom l v time s tr u ∧ Execution parent p rom l v time t tr z ∧
      u.status = .Running ∧ z.status = .Running := by
  by_cases valid : (l.buffers v).Valid v
  · obtain ⟨tr,u,z,h,k⟩ := executions one two left right same link ptr
    exact ⟨tr,u,z,h,k,journeyLive valid h.serial.run,journeyLive valid k.serial.run⟩
  have h := one.stages.challenge.validation
  have k := two.stages.challenge.validation
  rcases screen (child := (Callee (records p parent))) h.setup k.setup left right same link with
    ⟨e,u,z,a,b⟩ | ⟨e,a,_⟩
  · exact ⟨.early e,u,z,⟨(h.short a.result).complete,a.flow⟩,⟨(k.short b.result).complete,b.flow⟩,
      liveEnd a.result.run.path,liveEnd b.result.run.path⟩
  exact absurd a.launched.valid valid

#print axioms liveExecutions

variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment) {tr : Journey.Trace}
    (h : Execution c.info.scope c.info.context c.info.rom c.info.layout c.info.arg 0
      c.cpu tr t) (live : t.status = .Running) :
    ∃ out, c.Run env tr.observations out ∧ c.Result out ∧ (∀ event ∈ tr.observations, Crypto.Baseline.CallAccess c.info.scope (observedAccessEvent event)) := by
  have plan := c.entry.plan.stages.challenge
  have valid := plan.validation.setup.space.valid
  obtain ⟨out,walk,regs,cells⟩ := h.flow.run env c.fpcr 0 c.cpu rfl (fun _ _ => rfl)
  have placed : c.info.context.profile ∈ arm64ShaCalls :=
    c.entry.profile.symm ▸ Binding.installed c.info.context.image
  have fixed := h.flow.fixed placed
  have x18 : out.readReg64 .x18 = t.readReg64 .x18 := by
    simpa only [projection_read64] using
      (congrArg (fun cpu => cpu.readReg64 .x18) regs).symm
  have vec : out.vregs = t.vregs := (congrArg Arm64.State.vregs regs).symm
  exact ⟨⟨out,c.fpcr⟩,walk,⟨publish h.serial valid plan.held regs cells,
    (congrArg Arm64.State.status regs).symm.trans live,rfl,x18.trans fixed.platform,
    (Crypto.BlsXmd.ARM64.vector_registers vec).trans fixed.vectors,
    (congrArg Arm64.State.fpsr regs).symm.trans fixed.fpsr,
    (congrArg Arm64.State.tpidrEl0 regs).symm.trans fixed.threadPointer⟩,h.flow.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ (∀ event ∈ log, Crypto.Baseline.CallAccess c.info.scope (observedAccessEvent event)) ∧ (∀ event ∈ log, Crypto.Baseline.CallAccess d.info.scope (observedAccessEvent event)) := by
  cases c with
  | mk i s fp p =>
    cases d with
    | mk j t fq q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,u,z,h,k,live,alive⟩ := liveExecutions p.plan q.plan p.memory q.memory
        same.2.1 same.2.2 p.stack
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,s,fp,p⟩ left h live
      obtain ⟨y,path,ok,held⟩ := Call.realize ⟨i,t,fq,q⟩ right k alive
      exact ⟨o,y,xs.observations,h.serial.observed.2,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
