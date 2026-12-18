import Proofs.BlsHashToG2Point.X86Ambient
import Proofs.BlsHashToG2Point.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst}
attribute [local instance] isoProfile

open Crypto.X86_64.SHA (stablePlatform)

theorem Serial.realize (h : Serial base auth g msg dst a e s) (p : Policy l base auth sc)
    (inc : Included c.sc sc) (env : Environment sc) :
    ∃ m, Scheduled base c auth env 0 a e {s with mem := m} ∧
      KeepsBorrowed sc s.mem.read m.read ∧ Permits sc e := by
  cases h with
  | finish body ret =>
    cases body with
    | @run start mid last pre work post x _ y z _ =>
      have first := x.realize (c := c) p
      have rest := (z.append ret).realize (c := c) p
      obtain ⟨m,left,l⟩ := first.run env 0 a.mem (.refl _ _)
      obtain ⟨n,digest,h,access⟩ := schedule_worker inc y.path env (0+pre.length) m l
      obtain ⟨out,right,w⟩ := rest.run env (0+(pre++work).length) n h
      rw [List.append_assoc]
      refine ⟨out,.append (.append left (.worker digest)) right,w,?_⟩
      intro row hr
      rcases List.mem_append.mp hr with before | later
      · exact (List.mem_append.mp before).elim (first.access row) (access row)
      · exact rest.access row later

structure Public (base : Val) where
  layout : Layout
  msg : Input layout layout.msg
  dst : Input layout layout.dst
  context : Context
  top : Val
  auth : Authority
  sc : BorrowScope
  hash : Grant layout context top
  inc : Included context.sc sc
  profile : context.image.accelerated = hasADX
  policy : Policy layout base auth sc

structure Call (base : Val) where
  info : Public base
  cpu : Cpu
  initial : Initial base info.auth info.hash info.msg info.dst cpu
  protection : Protection info.layout info.msg info.dst info.sc (cpu.regs.get .rsp) 2808
  link : ReturnSlot info.layout cpu
  readLink : ∀ p, (callerLink cpu).Contains p → info.sc.shared p
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  codeFits : (⟨base,byteLength (instructions hasADX)⟩ : Region).Valid

abbrev Call.Environment (p : Call base) := Crypto.X86_64.Environment p.info.sc

def Call.Run (p : Call base) (env : p.Environment) (e : List Event) (out : Cpu) : Prop :=
  Scheduled base p.info.context p.info.auth env 0 p.cpu e out

noncomputable def Call.bound (p : Call base) := 21 + p.info.hash.plan.workerCost + suffixBound + 8

structure Call.Result (p : Call base) (out : Cpu) : Prop where
  published : Published p.info.layout p.info.sc (p.cpu.regs.get .rsp) 2808
    (byteView p.cpu.mem) (byteView out.mem) (out.regs.get .rax)
  abi : BlsXmd.X86_64.Returned p.cpu out
  platform : stablePlatform out = stablePlatform p.cpu

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ BlsXmd.X86_64.link p.cpu = BlsXmd.X86_64.link q.cpu

theorem Call.realize (p : Call base) (env : p.Environment)
    (serial : Serial base p.info.auth p.info.hash p.info.msg p.info.dst p.cpu e s)
    (result : Outcome p.info.layout p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Permits p.info.sc e := by
  obtain ⟨m,run,same,access⟩ := serial.realize p.info.policy p.info.inc env
  refine ⟨_,run,⟨?_,⟨result.abi.live,result.abi.stack,result.abi.pc,result.abi.preserved⟩,
    result.platform⟩,access⟩
  apply p.protection.publish p.initial.inputs.room.valid result.answer result.frame (result.failure p.protection.separate)
  intro q held
  simp only [byteView,Arm64.Memory.ofFn,same q held]

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Permits p.info.sc e ∧ Permits q.info.sc e := by
  cases p with
  | mk i a r h link read align fit =>
    cases q with
    | mk j b d k ret rights pos size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨u,v,e,n,first,last,left,right⟩ := serial_pair r d link ret
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,link,read,align,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,ret,rights,pos,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Serial.realize
#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsHashToG2Point.X86_64.Stages
