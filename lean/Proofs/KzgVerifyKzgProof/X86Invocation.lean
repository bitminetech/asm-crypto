import Proofs.KzgVerifyKzgProof.X86Fixed
import Proofs.KzgVerifyKzgProof.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {s : Cpu} {e : List Event}
open Crypto.X86_64.SHA (stablePlatform)

structure Public (base : Val) where
  layout : Layout
  arg : Input
  sc : BorrowScope
  auth : Authority
  rights : ScopedAuthority sc auth
  images : Images base sc

structure Call (base : Val) where
  info : Public base
  cpu : Cpu
  initial : Setup info.layout info.arg base info.auth cpu
  protection : Protection info.layout info.arg (stack cpu) info.sc
  link : Link info.layout info.arg cpu
  readLink : ∀ p, (linkSlot cpu).Contains p → info.sc.shared p
  argument : ∀ p, (⟨cpu.regs.get .rsp+8#64,8⟩ : Region).Contains p → info.sc.shared p
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  codeFits : (⟨base,byteLength (bytes hasADX)⟩ : Region).Valid

abbrev Call.Environment (p : Call base) := Crypto.X86_64.Environment p.info.sc

def Call.Run (p : Call base) (env : p.Environment) (e : List Event) (out : Cpu) : Prop :=
  Scheduled base p.info.auth env 0 p.cpu e out

noncomputable def Call.bound (_p : Call base) := instructionBound

structure Call.Result (p : Call base) (out : Cpu) : Prop where
  published : Post p.info.layout p.info.arg (stack p.cpu) p.info.sc (memory p.cpu) (memory out) (out.regs.get .rax)
  abi : BlsXmd.X86_64.Returned p.cpu out
  platform : stablePlatform out = stablePlatform p.cpu

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ BlsXmd.X86_64.link p.cpu = BlsXmd.X86_64.link q.cpu ∧ Stages.Same p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment)
    (serial : Journey base p.info.auth p.cpu e s)
    (result : Outcome p.info.layout p.info.arg p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Permits p.info.sc e := by
  have h := serial.realize p.initial.decoder.rights.entry p.info.rights p.info.images
  obtain ⟨m,run,same⟩ := h.run env 0 p.cpu.mem (.refl _ _)
  have access := h.access
  refine ⟨_,run,⟨?_,⟨result.abi.live,result.abi.stack,result.abi.pc,result.abi.preserved⟩,
    serial.fixed⟩,access⟩
  apply p.protection.publish p.initial.decoder.rights.entry.inputs.valid result.answer
  intro q held
  simp only [memory,byteView,Arm64.Memory.ofFn,same q held]

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Permits p.info.sc e ∧ Permits q.info.sc e := by
  cases p with
  | mk i a r h link read argument align fit =>
    cases q with
    | mk j b d k ret rights argumentB pos size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨e,u,v,n,first,last,left,right⟩ := r.serial d same.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,link,read,argument,align,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,ret,rights,argumentB,pos,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
