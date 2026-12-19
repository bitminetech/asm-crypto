import Proofs.BlsSign.RISCVAmbient
import Proofs.BlsSign.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsClearCofactor.RISCV64 (Live Retired Retirement)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

open Crypto.BlsClearCofactor.RISCV64 (Physical retire_ops retire_fp2)
variable {s : CPU} {base : Addr} {e : Trace}

open Crypto.Baseline (Region)

structure Public where
  layout : Layout
  msg : Input layout.child layout.msg
  dst : Input layout.child EthLib.Cryptography.Bls.Signatures.DST
  context : Context
  top : Addr
  sc : BorrowScope
  hash : Grant layout.child context top
  inc : Included context.sc sc

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Initial info.layout info.msg info.dst base info.sc info.hash cpu
  protection : Protection info.layout info.msg info.dst info.sc (cpu.reg 2) 3232
  rights : Grants info.sc (workerBase base) cpu
  secret : ParserText base cpu
  exec : cpu.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true
  link : cpu.reg 1 &&& ~~~(1#64) = cpu.reg 1
  aligned : (cpu.reg 2).toNat % 16 = 0
  codeFits : (⟨base,Crypto.Keccak256.byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Trace) (out : CPU) : Prop :=
  ∃ final serial, Serial base p.info.sc p.info.hash p.info.msg p.info.dst p.cpu log serial ∧
    Scheduled env.toAmbient 0 env.machine p.cpu p.cpu log final serial out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (p : Call base) := instructionBound p.info.hash

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Published p.info.layout (inputKey p.info.layout p.cpu) p.info.sc (p.cpu.reg 2) 3232 p.cpu.mem out.mem (out.reg 10#5)
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 2 = q.cpu.reg 2 ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧
    BlsSkToPk.accepted (inputKey p.info.layout p.cpu) = BlsSkToPk.accepted (inputKey q.info.layout q.cpu)

theorem Call.realize (p : Call base) (env : p.Environment)
    (serial : Serial base p.info.sc p.info.hash p.info.msg p.info.dst p.cpu e s)
    (result : Outcome p.info.layout p.cpu s) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Permits p.info.sc e := by
  have x := serial.realize (ctx := env.toAmbient) p.initial p.rights p.info.inc p.secret p.exec
  obtain ⟨last,out,run,live,sys,access⟩ := x.run 0 ⟨env.board,env.initial,.refl _ _⟩
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  refine ⟨out,⟨last,s,serial,run,live.state,sys⟩,⟨?_,⟨⟨(reg _).trans abi.gp,(reg _).trans abi.tp⟩,
    (reg _).trans abi.stack,fun i => (reg _).trans (abi.saved i)⟩,
    live.agree.pc.symm.trans result.returned⟩,access⟩
  rw [reg]
  exact p.protection.publish p.initial.entry.inputs.room result.answer live.agree.memory

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Permits p.info.sc e ∧ Permits q.info.sc e := by
  cases p with
  | mk i a r h grant textA ex link align fit =>
    cases q with
    | mk j b d k rights textB ey ret pos size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨u,v,e,n,first,last,left,right⟩ := serial_pair r d same.2.1 same.2.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,a,r,h,grant,textA,ex,link,align,fit⟩ x first left
      obtain ⟨t,path,ok,held⟩ := Call.realize ⟨i,b,d,k,rights,textB,ey,ret,pos,size⟩ y last right
      exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsSign.RISCV64.Stages
