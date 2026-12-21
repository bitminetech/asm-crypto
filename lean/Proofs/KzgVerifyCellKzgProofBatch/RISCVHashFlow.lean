import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerEntry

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

open Crypto.Kzg.CellChallenge.RISCV64 (Image WideExecution ScalarRun)
open Crypto.Kzg.CellChallenge.RISCV64.Qualified (Enough)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Entrance (stack)
open Entrance.Challenge (Invocation Delivery launch target)
open Entrance.Challenge.Delivery (Segment)
variable {img : Image} {es : Array Crypto.Kzg.CellChallenge.Entry}
  {h : Invocation ctx.place l v u p ys ps es s} {j : Delivery img h ctx.parent}
  {out : CPU × Machine}

inductive Hashing (ctx : Context) (img : Image) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | run {tick m x tail result} (c : Enough img (target ctx.place))
      (a : Crypto.Kzg.CellChallenge.RISCV64.Ambient c.body ctx.parent)
      (schedule : a.schedule = env.schedule) (start : a.firstTick = tick + c.head.length)
      (guard : ScalarRun env.schedule tick m x c.head a.machine a.first)
      (body : WideExecution a tail result) :
      Hashing ctx img env tick m x (nativeEvents (c.head ++ tail)) result.2 result.1

theorem digest (accept : Contains child (Hashing ctx img)) (g : Rights ctx s) (text : j.Text)
    (seg : Segment j ops body out) : Flow ctx child s (nativeEvents (ops ++ body)) out.1 := by
  have front := Flow.wrapper (child := child) g seg.setup
  have perm := seg.result.permissions
  have regs := seg.result.value.fixed
  rw [j.machine] at perm
  rw [j.env.seen,j.machine] at regs
  have back : Flow ctx child (launch ctx.place s) (nativeEvents body) out.1 := by
    refine ⟨⟨regs 3 (.inl rfl),regs 4 (.inr rfl)⟩,
      ⟨perm.trans front.next.domain,front.next.perm.keep perm,(seg.installed text).1.bytes,?_⟩,?_⟩
    · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun perm)]
      exact front.next.text.executable
    intro env tick m x live
    have agree := live.agree
    rw [← j.machine] at agree
    obtain ⟨a,source,schedule,start,first,sys⟩ :=
      Digest.guard j.env env.schedule tick live.board live.state agree
    have allowed := nativeRights seg.allowed
    obtain ⟨tail,rfl,ready⟩ := seg.result.body
    obtain ⟨actual,way,same⟩ := ready.run a source
    have path := Hashing.run (ctx := ctx) (env := env) j.child a schedule start first way
    obtain ⟨_,_,_,_,_,_,_,_,⟨_,state,system⟩,_⟩ := way
    exact ⟨_,_,.call (accept env path),
      ⟨live.board.of_system (sys.trans system),state,same⟩,sys.trans system,allowed⟩
  simpa only [nativeEvents,List.map_append] using front.append back

#print axioms digest
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
