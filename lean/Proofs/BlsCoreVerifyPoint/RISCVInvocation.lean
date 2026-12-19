import Proofs.BlsCoreVerifyPoint.RISCVSchedule
import Proofs.BlsCoreVerifyPoint.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsHashToG2Point (Input savedAt)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants CofactorSpace)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

structure Public where
  layout : Layout
  msg : Input layout.hash layout.msg
  dst : Input layout.hash DST
  context : Context
  top : Addr
  sc : BorrowScope
  hash : Grant layout.hash context top
  inc : Included context.sc sc

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Setup info.layout info.msg info.dst base info.sc info.hash cpu
  protection : Protection info.layout (stack cpu) info.msg info.dst info.sc
  ready : AccessReady base info.sc cpu
  images : Images info.layout info.msg base info.top info.sc
  aligned : (cpu.reg 2).toNat % 16 = 0
  codeFits : (⟨base,byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ final serial, Journey base p.info.sc p.info.hash p.info.msg p.info.dst p.cpu log serial ∧
    Scheduled env.toAmbient 0 env.machine p.cpu log final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (p : Call base) := instructionBound p.info.hash

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Post p.info.layout (stack p.cpu) p.info.sc p.cpu.mem out.mem
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧ Stages.Same p.info.layout p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment) {log : Log}
    (serial : Journey base p.info.sc p.info.hash p.info.msg p.info.dst p.cpu log s)
    (result : Outcome p.info.layout p.cpu s) :
    ∃ out, p.Run env log out ∧ p.Result out ∧ Allowed p.info.sc log := by
  have x := (serial.realize (ctx := env.toAmbient) p.info.inc p.images p.initial.ram p.ready).1
  obtain ⟨last,out,run,live,sys,access⟩ := x.run 0 ⟨env.board,env.initial,.refl _ _⟩
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  exact ⟨out,⟨last,s,serial,run,live.state,sys⟩,⟨p.protection.publish p.initial.entry.inputs.space.layout
    result.result result.effect live.agree.memory,⟨⟨(reg _).trans abi.gp,(reg _).trans abi.tp⟩,
    (reg _).trans abi.stack,fun i => (reg _).trans (abi.saved i)⟩,
    live.agree.pc.symm.trans result.pc⟩,access⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a r h grant images align fit =>
    cases q with
    | mk j b d k rights code pos size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨e,u,v,n,first,last,left,right⟩ := r.serial d same.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,grant,images,align,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,rights,code,pos,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
