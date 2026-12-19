import Proofs.KzgTrustedSetupOfBytes.ARMAmbient
import Proofs.KzgTrustedSetupOfBytes.Protection
import Proofs.BlsXmd.ARMTransport

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.BlsHashToG2Point.ARM64.Stages (Allowed)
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
  input : Input
  layout : Layout input
  fast : Bool
  sc : BorrowScope

structure Call (base : Address) where
  info : Public
  cpu : CPU
  fpcr : BitVec 32
  initial : Setup info.layout base info.fast cpu
  protection : Protection info.layout info.sc (stack cpu)
  perm : ScopedPermissions info.sc cpu.mem
  aligned : base.toNat % 4 = 0
  link : (cpu.readReg64 .lr).toNat % 4 = 0
  codeFits : (⟨base,Crypto.Keccak256.byteLength Crypto.KzgTrustedSetupOfBytes.Image.arm64Instructions⟩ : Region).Valid

variable {base : Address}

abbrev Call.Environment (p : Call base) := BorrowEnvironment p.info.sc (fun _ => True)

def Call.Run (p : Call base) (env : p.Environment) (e : List InstructionObservation) (out : Machine) : Prop :=
  FramedSchedule (image base) env
    modelStep (modelEnvironment env) 0 ⟨p.cpu,p.fpcr⟩ e out

noncomputable def Call.bound (_p : Call base) := instructionBound

structure Call.Result (p : Call base) (out : Machine) : Prop where
  published : Post p.info.layout p.info.sc (stack p.cpu) p.cpu.mem out.cpu.mem (out.cpu.readReg64 .x0)
  abi : ProfileABI p.info.fast p.cpu out.cpu
  fpcr : out.fpcr = p.fpcr
  returned : out.cpu.pc = p.cpu.readReg64 .lr
  live : out.cpu.status = .Running

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ Stages.Same p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment)
    {s : CPU} {e : List InstructionObservation}
    (serial : Journey base p.cpu e s)
    (result : Outcome p.info.layout p.info.fast p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.info.sc e := by
  obtain ⟨out,run,regs,mem,allowed⟩ := serial.realize p.perm env p.fpcr
  have val : out.readReg64 .x0 = s.readReg64 .x0 := by
    rw [← projection_read64 out,← regs,projection_read64]
  exact ⟨⟨out,p.fpcr⟩,run,⟨val.symm ▸ p.protection.publish p.initial.entry.inputs result.answer mem,result.abi.transport regs,rfl,
    (congrArg Arm64.State.pc regs).symm.trans result.pc,
    (congrArg Arm64.State.status regs).symm.trans result.live⟩,allowed⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a fp r h perm align ret fit =>
    cases q with
    | mk j b fq d k rights pos link size =>
      obtain ⟨eq,pub⟩ := same
      change i = j at eq
      subst j
      obtain ⟨e,u,v,n,first,last,left,right⟩ := r.serial d pub
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,fp,r,h,perm,align,ret,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,fq,d,k,rights,pos,link,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
