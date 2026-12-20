import Proofs.KzgVerifyImpl.RISCVSchedule
import Proofs.KzgVerifyImpl.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsMillerLoop (Stack)
open Crypto.KzgVerifyImpl.Image
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

structure Public where
  layout : Layout
  arg : Input
  sc : BorrowScope

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Setup info.layout info.arg base info.sc cpu
  protection : Protection info.layout (stack cpu) info.sc
  ready : Grants info.sc base cpu
  images : Images base info.sc
  aligned : (cpu.reg 2).toNat % 16 = 0
  codeFits : (⟨base,byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ final serial, Journey base p.info.sc p.cpu log serial ∧
    Scheduled env.toAmbient 0 env.machine p.cpu log final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (_p : Call base) := instructionBound

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Post p.info.layout (stack p.cpu) p.info.arg p.info.sc p.cpu.mem out.mem
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧ Stages.Same p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment) {log : Log}
    (serial : Journey base p.info.sc p.cpu log s)
    (result : Outcome p.info.layout p.info.arg p.cpu s) :
    ∃ out, p.Run env log out ∧ p.Result out ∧ Allowed p.info.sc log := by
  have x := (serial.realize (ctx := env.toAmbient) p.images p.ready).1
  obtain ⟨last,out,run,live,sys,access⟩ := x.run 0 ⟨env.board,env.initial,.refl _ _⟩
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  exact ⟨out,⟨last,s,serial,run,live.state,sys⟩,⟨p.protection.publish p.initial.entry.space.layout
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

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
