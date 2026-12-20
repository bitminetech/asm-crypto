import Proofs.BlsFastAggregateVerifyCached.RISCVSerial
import Proofs.BlsFastAggregateVerifyCached.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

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
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

open Crypto.BlsCoreVerify.RISCV64.Stages (Scheduled Log Allowed)

structure Public where
  layout : Layout
  msg : Input layout.hash layout.msg
  dst : Input layout.hash DST
  context : Context
  top : Addr
  sc : BorrowScope
  hash : layout.fits → Grant layout.hash context top
  inc : Included context.sc sc

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Setup info.layout info.msg info.dst base info.sc info.hash cpu
  protection : Protection info.layout info.msg info.dst info.sc (stack cpu) cpu.mem
  valid : ValidCache info.layout.table.count (info.layout.table.entryAt cpu.mem)
  images : ∀ k : Stack, BlsCoreVerifyPoint.RISCV64.Stages.Images (info.layout.core k) info.msg
    (base + BitVec.ofInt 64 CallSite.core.delta) info.top info.sc
  codeFits : (⟨base,byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ final,
    Scheduled env.toAmbient 0 env.machine p.cpu log final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (p : Call base) := instructionBound p.info.hash

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Post p.info.layout p.info.sc (stack p.cpu) p.cpu.mem out.mem (out.reg 10#5)
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧ Stages.Same p.info.layout p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment) {log : Log}
    {last : Snapshot} (run : Full env.toAmbient (initialSnapshot env.machine p.cpu) log last)
    (result : Outcome p.info.layout p.cpu last.cpu) : p.Run env log last.actual ∧ p.Result last.actual ∧ Allowed p.info.sc log := by
  have live := run.live
  have reg (i : Crypto.RISCV64.Reg) : last.actual.reg i = last.cpu.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  exact ⟨⟨last.machine,run.run,live.state,run.system⟩,⟨by rw [reg];exact p.protection.publish p.initial.entry.inputs p.valid result.answer live.agree.memory,⟨⟨(reg _).trans abi.gp,(reg _).trans abi.tp⟩,
    (reg _).trans abi.stack,fun i => (reg _).trans (abi.saved i)⟩,
    live.agree.pc.symm.trans result.pc⟩,run.allowed⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a r h grant images fit =>
    cases q with
    | mk j b d k rights code size =>
      have eq : i = j := same.1
      subst j
      have l : (initialSnapshot x.machine a).live i.sc := ⟨x.board,x.initial,.refl _ _⟩
      have z : (initialSnapshot y.machine b).live i.sc := ⟨y.board,y.initial,.refl _ _⟩
      obtain ⟨e,u,v,first,last,left,right,n⟩ :=
        r.serial (left := x.toAmbient) (right := y.toAmbient) d same.2.2 ⟨i.inc,images⟩ l z
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,a,r,h,grant,images,fit⟩ x first left
      obtain ⟨path,ok,held⟩ := Call.realize ⟨i,b,d,k,rights,code,size⟩ y last right
      exact ⟨u.actual,v.actual,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
