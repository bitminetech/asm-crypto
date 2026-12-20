import Proofs.KzgVerifyKzgProof.ARMAmbient
import Proofs.KzgVerifyKzgProof.Protection
import Proofs.BlsXmd.ARMTransport

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)

open Crypto.ARM64.Imported (projection_read64)
open Crypto.BlsXmd.ARM64 (ProfileABI)
open Crypto.HMACSHA256 (BorrowedNative)
local notation "Machine" => Crypto.ARM64.CallFrame.State

def Allowed (sc : BorrowScope) (e : List InstructionObservation) :=
  ∀ a ∈ e, CallAccess sc (observedAccessEvent a)

structure Public where
  layout : Layout
  arg : Input
  sc : BorrowScope

structure Call (base : Address) where
  info : Public
  cpu : CPU
  fpcr : BitVec 32
  initial : Setup info.layout info.arg base false cpu
  protection : Protection info.layout info.arg (stack cpu) info.sc
  perm : ScopedPermissions info.sc cpu.mem
  spAligned : cpu.sp.toNat % 16 = 0
  aligned : base.toNat % 4 = 0
  link : (cpu.readReg64 .lr).toNat % 4 = 0
  codeFits : (⟨base,Crypto.Keccak256.byteLength Crypto.KzgVerifyKzgProof.Image.arm64Instructions⟩ : Region).Valid

variable {base : Address}

abbrev Call.Environment (p : Call base) := BorrowEnvironment p.info.sc (fun _ => True)

def Call.Run (p : Call base) (env : p.Environment) (e : List InstructionObservation) (out : Machine) : Prop :=
  FramedSchedule (image base) env modelStep (modelEnvironment env) 0 ⟨p.cpu,p.fpcr⟩ e out

noncomputable def Call.bound (_p : Call base) := instructionBound

structure Call.Result (p : Call base) (out : Machine) : Prop where
  published : Post p.info.layout p.info.arg (stack p.cpu) p.info.sc p.cpu.mem out.cpu.mem (out.cpu.readReg64 .x0)
  abi : ProfileABI false p.cpu out.cpu
  fpcr : out.fpcr = p.fpcr
  returned : out.cpu.pc = p.cpu.readReg64 .lr
  live : out.cpu.status = .Running

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ Stages.Same p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment)
    {s : CPU} {e : List InstructionObservation}
    (serial : Journey base p.cpu e s)
    (result : Outcome p.info.layout p.info.arg false p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.info.sc e := by
  have allowed := serial.linked.borrowed_accesses p.perm
  obtain ⟨out,walk,regs,mem⟩ := serial.linked.scheduled_owned env allowed 0 p.cpu rfl (fun _ _ => rfl)
  have code : out.readReg64 .x0 = s.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 .x0) regs).symm
  exact ⟨⟨out,p.fpcr⟩,lift_schedule walk p.fpcr,⟨p.protection.publish p.initial.decoder.rights.entry.inputs.valid
    (code.symm ▸ result.answer) mem,result.abi.transport regs,rfl,
    (congrArg Arm64.State.pc regs).symm.trans result.pc,
    (congrArg Arm64.State.status regs).symm.trans result.live⟩,allowed⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a fp r h perm sp align ret fit =>
    cases q with
    | mk j b fq d k rights other pos link size =>
      obtain ⟨eq,pub⟩ := same
      change i = j at eq
      subst j
      obtain ⟨e,u,v,n,first,last,left,right⟩ := r.serial d pub
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,fp,r,h,perm,sp,align,ret,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,fq,d,k,rights,other,pos,link,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
