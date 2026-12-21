import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Initial (records)
open Initialize (frame first)
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}
variable {ticks : Nat → Nat} {m n d : Machine} {x y z : CPU} {tick : Nat} {env : Ambient parent}
    {a : Batch} {entry other : CPU} {tr : Validation.Trace}

variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment) {tr : Journey.Trace}
    {last : Machine} {out : CPU}
    (h : Execution c.info.scope c.info.context c.info.rom c.info.layout c.info.arg 0
      env.toAmbient 0 env.machine c.cpu c.cpu tr last t out) :
    c.Run env tr.observations out ∧ c.Result out ∧ Allowed c.info.scope tr.observations := by
  have plan := c.entry.plan.stages.challenge
  have valid := plan.validation.setup.space.valid
  have post := publish h.serial valid plan.held h.visit.live.agree
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = t.reg i := by
    simp only [CPU.reg,h.visit.live.agree.registers]
  exact ⟨⟨last,h.visit.path,h.visit.live.state,h.visit.system⟩,
    ⟨post,exactReturn post.restore c.entry.link,
      (reg 3).trans h.visit.fixed.gp,(reg 4).trans h.visit.fixed.tp⟩,h.visit.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ Allowed c.info.scope log ∧ Allowed d.info.scope log := by
  cases c with
  | mk i s p =>
    cases d with
    | mk j t q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,m,u,o,n,z,y,h,k⟩ := executions (env := left.toAmbient) (otherEnv := right.toAmbient)
        (tick := 0) p.plan q.plan p.links p.memory q.memory same.2.1 p.stack
        (m := left.machine) (m' := right.machine) (x := s) (x' := t)
        ⟨left.board,left.initial,.refl _ _⟩ ⟨right.board,right.initial,.refl _ _⟩
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,s,p⟩ left h
      obtain ⟨path,ok,held⟩ := Call.realize ⟨i,t,q⟩ right k
      exact ⟨o,y,xs.observations,h.serial.observed.2,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
