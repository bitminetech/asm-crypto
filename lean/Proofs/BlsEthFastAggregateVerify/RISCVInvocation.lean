import Proofs.BlsEthFastAggregateVerify.RISCVComplete
import Proofs.BlsEthFastAggregateVerify.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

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
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

open Crypto.BlsCoreVerify.RISCV64.Stages (Scheduled Log Allowed)

structure Public where
  layout : Layout
  msg : Input layout.child.hash layout.msg
  dst : Input layout.child.hash DST
  context : Context
  top : Addr
  sc : BorrowScope
  hash : layout.verifies → Grant layout.child.hash context top
  inc : Included context.sc sc

structure Call (base : Addr) where
  info : Public
  cpu : CPU
  initial : Setup info.layout info.msg info.dst base info.sc info.hash cpu
  protection : Protection info.layout info.msg info.dst info.sc (stack cpu)
  ready : AccessReady base info.sc cpu
  platform : Platform info.layout info.msg base info.top info.sc cpu
  codeFits : (⟨base,byteLength riscvInstructions + 2⟩ : Region).Valid

structure Call.Environment (p : Call base) extends Ambient p.info.sc where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ final,
    Scheduled env.toAmbient 0 env.machine p.cpu log final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

noncomputable def Call.bound (p : Call base) := instructionBound (base := base) p.info.hash p.cpu

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Post p.info.layout p.info.sc (stack p.cpu) p.cpu.mem out.mem (out.reg 10#5)
  abi : BlsXmd.RISCV64.ABI p.cpu out
  returned : out.pc = p.cpu.reg 1

def Call.Same (p q : Call base) : Prop :=
  p.info = q.info ∧ p.cpu.reg 1 = q.cpu.reg 1 ∧ Stages.Same p.info.layout p.cpu q.cpu

theorem Call.realize (p : Call base) (env : p.Environment) {log : Log}
    {n : Machine} {s out : CPU} (run : Execution base env.toAmbient env.machine p.cpu log n s out)
    (result : Outcome p.info.layout p.cpu s) : p.Run env log out ∧ p.Result out ∧ Allowed p.info.sc log := by
  have live := run.live
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by simp only [CPU.reg,live.agree.registers]
  have abi := result.abi
  exact ⟨⟨n,run.run,live.state,run.system⟩,⟨by rw [reg];exact p.protection.publish p.initial.entry.inputs result.answer live.agree.memory,⟨⟨(reg _).trans abi.gp,(reg _).trans abi.tp⟩,
    (reg _).trans abi.stack,fun i => (reg _).trans (abi.saved i)⟩,
    live.agree.pc.symm.trans result.pc⟩,run.rights⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.info.sc e ∧ Allowed q.info.sc e := by
  cases p with
  | mk i a r h grant images fit =>
    cases q with
    | mk j b d k rights code size =>
      have eq : i = j := same.1
      subst j
      obtain ⟨e,sa,sb,ma,mb,u,v,n,first,last,left,right⟩ := r.complete d same.2.2 i.inc
        images code grant rights h.keyHeld x.toAmbient y.toAmbient x.board y.board x.initial y.initial
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,a,r,h,grant,images,fit⟩ x first left
      obtain ⟨path,ok,held⟩ := Call.realize ⟨i,b,d,k,rights,code,size⟩ y last right
      exact ⟨u,v,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
