import Proofs.KzgVerifyCellKzgProofBatch.RISCVInvocation
import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

variable {base : Address}
theorem Call.realize (c : Call base) (env : c.Environment) {last : Machine} {out : CPU}
    (h : Validation.Journey c.info.image c.info.rom c.info.program.parent c.info.program.place
      c.info.layout c.info.arg c.cpu e t)
    (r : Visit c.info.program (Callee c.info.program c.info.image) env.toAmbient 0 env.machine
      c.cpu c.cpu e last t out) : c.Run env e out ∧ c.Result out ∧ Allowed c.info.program.parent e := by
  have post := c.entry.publish (h.result c.entry.plan) r.live.agree
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = t.reg i := by simp only [CPU.reg,r.live.agree.registers]
  exact ⟨⟨last,r.path,r.live.state,r.system⟩,
    ⟨post,post.restored.ret.trans c.entry.link,
      (reg 3).trans r.fixed.gp,(reg 4).trans r.fixed.tp⟩,r.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ Allowed c.info.program.parent log ∧ Allowed d.info.program.parent log := by
  cases c with
  | mk i s p =>
    cases d with
    | mk j t q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,_,_,h,k,_,o,_,y,a,b⟩ := journey (child := Callee i.program i.image)
        (fun _ {_ _ _ _ _ _} r => .pointWork r) (fun _ {_ _ _ _ _ _} r => .checking r)
        p.links.arithmetic p.rights q.rights left.toAmbient right.toAmbient 0
        (start := left.machine) (finish := right.machine) (x := s) (y := t)
        ⟨left.board,left.initial,.refl _ _⟩ ⟨right.board,right.initial,.refl _ _⟩
        p.links.points p.indexes q.indexes p.plan q.plan same.2.1
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,s,p⟩ left h a
      obtain ⟨path,ok,held⟩ := Call.realize ⟨i,t,q⟩ right k b
      exact ⟨o,y,xs,h.bound,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
