import Proofs.KzgVerifyBlobKzgProofBatch.RISCVNativeSerial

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

theorem proceed {otherEnv : Ambient parent} {m' n' : Machine} {x' y' : CPU}
    (one : Validation.Plan parent ticks p rom l v time s)
    (two : Validation.Plan parent ticks p rom l v time t)
    (same : s.reg 2 = t.reg 2) (ptr : p.stack = (frame s).child)
    (ptr' : p.stack = (frame t).child) (links : Links parent p v (l.buffers v))
    (left : Validation.ToRows parent p l v s ops tr u)
    (right : Validation.ToRows parent p l v t ops tr other)
    (path : Visit (records p parent) (Callee (records p parent)) env tick m s x
      (nativeEvents ops ++ tr.observations) n u y)
    (path' : Visit (records p parent) (Callee (records p parent)) otherEnv tick m' t x'
      (nativeEvents ops ++ tr.observations) n' other y') :
    ∃ xs m₁ a₁ b₁ m₂ a₂ b₂, Execution parent p rom l v time env tick m s x xs m₁ a₁ b₁ ∧
      Execution parent p rom l v time otherEnv tick m' t x' xs m₂ a₂ b₂ := by
  have h := one.stages.challenge
  have k := two.stages.challenge
  obtain ⟨a,rows,_,ref⟩ := left.batch
  obtain ⟨b,otherRows,_,_⟩ := right.batch
  have eq : a = b := by
    have data := rows.done.symm.trans otherRows.done
    cases data
    rfl
  subst b
  obtain ⟨log,i,j,firstRun,nextRun⟩ := (h.support left ptr rows).pair
    (k.support right ptr' otherRows) (left.stack.trans right.stack.symm)
    h.validation.setup.space.valid.extent rows otherRows
  obtain ⟨_,_,a₀⟩ := seeded h ptr left rows ref path firstRun
  obtain ⟨_,_,b₀⟩ := seeded k ptr' right otherRows ref path' nextRun
  have stack : i.reg 2 = j.reg 2 := by
    rw [a₀.seed.current.stack,b₀.seed.current.stack]
    unfold Initialize.frame
    rw [same]
  obtain ⟨check,c,d,r,q⟩ := (one.stages.support a₀.seed).pair (two.stages.support b₀.seed)
    a₀.seed.valid.ready stack a₀.seed.result b₀.seed.result
  have firstEnd := one.stages.finish a₀.seed r
  have otherEnd := two.stages.finish b₀.seed q
  have sp : c.reg 2 = d.reg 2 := by rw [firstEnd.stack,otherEnd.stack,← ptr,← ptr']
  have ex := firstEnd.exit (one.exit firstEnd)
  have ey := otherEnd.exit (two.exit otherEnd)
  obtain ⟨_,_,xRun⟩ := executed one ptr links a₀ r ex
  obtain ⟨last,final,yRun⟩ := executed two ptr' links b₀ q ey
  refine ⟨_,_,_,_,last,Success.cpu d,final,xRun,?_⟩
  rw [ex.trace ey sp]
  exact yRun

#print axioms proceed

theorem executions {otherEnv : Ambient parent} {m' : Machine} {x' : CPU}
    (one : Validation.Plan parent ticks p rom l v time s)
    (two : Validation.Plan parent ticks p rom l v time t)
    (links : (l.buffers v).Valid v → Links parent p v (l.buffers v))
    (left : Memory (records p parent) s) (right : Memory (records p parent) t)
    (same : s.reg 2 = t.reg 2) (ptr : p.stack = (frame s).child)
    (a : Live parent m s x) (b : Live parent m' t x') :
    ∃ xs m₁ a₁ b₁ m₂ a₂ b₂, Execution parent p rom l v time env tick m s x xs m₁ a₁ b₁ ∧
      Execution parent p rom l v time otherEnv tick m' t x' xs m₂ a₂ b₂ := by
  have h := one.stages.challenge.validation
  have k := two.stages.challenge.validation
  rcases screen (child := Callee (records p parent)) h.setup k.setup left right same with
    ⟨e,u,z,i,j⟩ | ⟨e,i,j⟩
  · obtain ⟨_,_,r⟩ := i.flow.visit env tick a
    obtain ⟨_,_,q⟩ := j.flow.visit otherEnv tick b
    exact ⟨.early e,_,u,_,_,z,_,⟨(h.short i.result).complete,r⟩,⟨(k.short j.result).complete,q⟩⟩
  have ptr' : p.stack = (frame t).child := by
    rw [ptr]
    unfold Initialize.frame
    rw [same]
  have text := links i.launched.valid
  obtain ⟨_,_,r⟩ := i.flow.visit env tick a
  obtain ⟨_,_,q⟩ := j.flow.visit otherEnv tick b
  obtain ⟨tr,_,u,_,_,z,_,check,firstLoop,secondLoop⟩ :=
    validationPair Callee.hasDecoder Callee.hasComputing text.rows
      (h.validation i.launched i.columns ptr) (k.validation j.launched j.columns ptr')
      env otherEnv (tick + (nativeEvents e).length) .first .first
      i.launched.valid.start j.launched.valid.start r.rights q.rights r.live q.live
  have p₁ := r.append firstLoop.visit
  have p₂ := q.append secondLoop.visit
  cases check with
  | some err =>
    exact ⟨.full e (.rejected (.rejected (.rejected tr))),_,u,_,_,z,_,
      ⟨(h.badRow i.launched ptr i.path firstLoop.run).complete,p₁⟩,
      ⟨(k.badRow j.launched ptr' j.path secondLoop.run).complete,p₂⟩⟩
  | none =>
    exact proceed one two same ptr ptr' text
      (h.validated i.launched i.columns ptr i.path firstLoop.run)
      (k.validated j.launched j.columns ptr' j.path secondLoop.run) p₁ p₂

#print axioms executions
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
