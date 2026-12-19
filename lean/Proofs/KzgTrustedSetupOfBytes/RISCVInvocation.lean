import Proofs.KzgTrustedSetupOfBytes.RISCVAmbient
import Proofs.KzgTrustedSetupOfBytes.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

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

open Crypto.KzgTrustedSetupOfBytes.Image
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open Crypto.BlsClearCofactor.RISCV64 (Retirement Live)

structure Public where
  input : Input
  layout : Layout input
  sc : BorrowScope

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Setup info.layout base info.sc cpu
  protection : Protection info.layout info.sc (stack cpu)
  ready : Grants info.sc base cpu
  codeFits : (⟨base,byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Trace) (out : CPU) : Prop :=
  ∃ final,
    Retirement env.schedule 0 env.machine p.cpu log final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (_p : Call base) := instructionBound

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Post p.info.layout p.info.sc (stack p.cpu) p.cpu.mem out.mem (out.reg 10#5)
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧ Stages.Same p.cpu q.cpu


theorem Call.realize (p : Call base) (env : p.Environment)
    {log : Trace} {s : CPU} (path : Journey base p.info.sc p.cpu log s)
    (result : Outcome p.info.layout p.cpu s) :
    ∃ out, p.Run env log out ∧ p.Result out ∧ Permits p.info.sc log := by
  have start : Live p.info.sc env.machine p.cpu p.cpu := ⟨env.board,env.initial,.refl _ _⟩
  obtain ⟨n,out,run,live,sys,held⟩ := (path.realize (ctx := env.toAmbient) p.ready).1.run 0 start
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  exact ⟨out,⟨n,run,live.state,sys⟩,⟨by rw [reg];exact p.protection.publish p.initial.entry.inputs result.answer live.agree.memory,
    ⟨⟨(reg _).trans abi.gp,(reg _).trans abi.tp⟩,(reg _).trans abi.stack,fun i => (reg _).trans (abi.saved i)⟩,
    live.agree.pc.symm.trans result.pc⟩,held⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Permits p.info.sc e ∧ Permits q.info.sc e := by
  cases p with
  | mk i a r h grant fit =>
    cases q with
    | mk j b d k rights size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨e,u,v,n,first,last,left,right⟩ := r.serial d same.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,grant,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,rights,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
