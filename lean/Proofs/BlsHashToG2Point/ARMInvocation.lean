import Proofs.BlsHashToG2Point.ARMAmbient
import Proofs.BlsHashToG2Point.Protection
import Proofs.BlsXmd.ARMTransport

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.BlsXmd.ARM64 (Schedule)

open Crypto.ARM64.Imported (projection_read64)
open Crypto.BlsXmd.ARM64 (ProfileABI)
open Crypto.HMACSHA256 (BorrowedNative)
local notation "Machine" => Crypto.ARM64.CallFrame.State

structure Public where
  layout : Layout
  msg : Input layout layout.msg
  dst : Input layout layout.dst
  context : Context
  top : Address
  sc : BorrowScope
  hash : Grant layout context top
  inc : Includes sc context.sc

structure Call (base : Address) where
  info : Public
  cpu : CPU
  fpcr : BitVec 32
  initial : Initial base info.hash info.msg info.dst cpu
  protection : Protection info.layout info.msg info.dst info.sc cpu.sp 3008
  perm : ScopedPermissions info.sc cpu.mem
  aligned : base.toNat % 4 = 0
  link : (cpu.readReg64 .lr).toNat % 4 = 0
  codeFits : (⟨base,248⟩ : Region).Valid

variable {base : Address}

abbrev Call.Environment (p : Call base) := BorrowEnvironment p.info.sc (fun _ => True)

def Call.Run (p : Call base) (env : p.Environment) (e : List InstructionObservation) (out : Machine) : Prop :=
  Schedule (image base p.info.context) env p.info.context.image.fast p.info.context.sha
    modelStep (modelEnvironment env) 0 ⟨p.cpu,p.fpcr⟩ e out

noncomputable def Call.bound (p : Call base) := 23 + p.info.hash.plan.workerCost + suffixBound + 7

structure Call.Result (p : Call base) (out : Machine) : Prop where
  published : Published p.info.layout p.info.sc p.cpu.sp 3008 p.cpu.mem out.cpu.mem (out.cpu.readReg64 .x0)
  abi : ProfileABI p.info.context.image.fast p.cpu out.cpu
  fpcr : out.fpcr = p.fpcr
  returned : out.cpu.pc = p.cpu.readReg64 .lr
  live : out.cpu.status = .Running

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.readReg64 .lr = q.cpu.readReg64 .lr

theorem Call.realize (p : Call base) (env : p.Environment)
    {s : CPU} {e : List InstructionObservation}
    (serial : Serial base p.info.hash p.info.msg p.info.dst p.cpu e s)
    (result : Outcome p.info.layout p.info.context p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.info.sc e := by
  obtain ⟨out,run,regs,mem,allowed⟩ := serial.realize (env := env) p.initial p.perm p.info.inc
    p.fpcr 0 p.cpu rfl (fun _ _ => rfl)
  have value : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun st => st.readReg64 .x0) regs
  refine ⟨⟨out,p.fpcr⟩,run,⟨?_,result.abi.transport regs,rfl,
    (congrArg Arm64.State.pc regs).symm.trans result.returned,
    (congrArg Arm64.State.status regs).symm.trans result.live⟩,allowed⟩
  exact value ▸ p.protection.publish p.initial.inputs.room.valid result.answer result.frame (result.failure p.protection.separate) mem

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a fp r h perm align ret fit =>
    cases q with
    | mk j b fq d k rights pos link size =>
      obtain ⟨eq,same⟩ := same
      change i = j at eq
      subst j
      obtain ⟨u,v,e,n,first,last,left,right⟩ := serial_pair r d same
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,fp,r,h,perm,align,ret,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,fq,d,k,rights,pos,link,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsHashToG2Point.ARM64.Stages
