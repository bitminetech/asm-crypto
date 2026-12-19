import Proofs.BlsSign.X86Platform
import Proofs.BlsSign.X86Ambient
import Proofs.BlsSign.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {s : Cpu} {e : List Event}
open Crypto.X86_64.SHA (stablePlatform)

structure Public (base : Val) where
  layout : Layout
  msg : Input layout.child layout.msg
  dst : Input layout.child EthLib.Cryptography.Bls.Signatures.DST
  context : Context
  top : Val
  auth : Authority
  sc : BorrowScope
  hash : Grant layout.child context top
  inc : Included context.sc sc
  profile : context.image.accelerated = hasADX
  policy : Policy layout.child (workerBase base) auth sc

structure Call (base : Val) where
  info : Public base
  cpu : Cpu
  initial : Initial info.layout info.msg info.dst base info.auth info.hash cpu
  protection : Protection info.layout info.msg info.dst info.sc (cpu.regs.get .rsp) 2904
  link : Link info.layout cpu
  readLink : ∀ p, (linkSlot cpu).Contains p → info.sc.shared p
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  codeFits : (⟨base,byteLength (instructions hasADX)⟩ : Region).Valid

abbrev Call.Environment (p : Call base) := Crypto.X86_64.Environment p.info.sc

def Call.Run (p : Call base) (env : p.Environment) (e : List Event) (out : Cpu) : Prop :=
  Scheduled base p.info.context p.info.auth env 0 p.cpu e out

noncomputable def Call.bound (p : Call base) := instructionBound p.info.hash

structure Call.Result (p : Call base) (out : Cpu) : Prop where
  published : Published p.info.layout (inputKey p.info.layout p.cpu) p.info.sc (p.cpu.regs.get .rsp) 2904
    (byteView p.cpu.mem) (byteView out.mem) (out.regs.get .rax)
  abi : BlsXmd.X86_64.Returned p.cpu out
  platform : stablePlatform out = stablePlatform p.cpu

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.regs.get .rsp = q.cpu.regs.get .rsp ∧ BlsXmd.X86_64.link p.cpu = BlsXmd.X86_64.link q.cpu ∧
    BlsSkToPk.accepted (inputKey p.info.layout p.cpu) = BlsSkToPk.accepted (inputKey q.info.layout q.cpu)

theorem Call.realize (p : Call base) (env : p.Environment)
    (serial : Serial base p.info.auth p.info.hash p.info.msg p.info.dst p.cpu e s)
    (result : Outcome p.info.layout p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Permits p.info.sc e := by
  have h := serial.realize p.initial p.info.policy p.info.inc env
  obtain ⟨m,run,same⟩ := h.run env 0 p.cpu.mem (.refl _ _)
  have access := h.access
  refine ⟨_,run,⟨?_,⟨result.abi.live,result.abi.stack,result.abi.pc,result.abi.preserved⟩,
    serial.platform p.initial⟩,access⟩
  apply p.protection.publish p.initial.entry.inputs.room result.answer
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
      obtain ⟨u,v,e,n,first,last,left,right⟩ := serial_pair r d same.2.1 same.2.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,link,read,align,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,ret,rights,pos,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsSign.X86_64.Stages
