import Proofs.KzgFrPow.X86Platform
import Proofs.KzgVerifyCellKzgProofBatch.X86PowerFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86SumVector

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ReadsAgree ReportedAccess)
open Crypto.X86_64.FieldReplay (fetch_agrees fetch)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses authorized_event)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.FrPow.X86_64 (LinkedForm)
open Crypto.Baseline (CallAccess)

inductive VectorSchedule (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : VectorSchedule ctx env tick s [] s
  | step {tick : Nat} {s t : Cpu} {i : Instr} {log : Log} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch decodeChunk (Calls.bytes ctx.place.adx .verify) ctx.place.base
        {s with mem := env.memory tick s} = some i)
      (form : LinkedForm s i data) (grants : PermittedAccesses ctx.place.auth s i data)
      (later : VectorSchedule ctx env (tick+1) (X86.step i {s with mem := env.memory tick s}) log t) :
      VectorSchedule ctx env tick s ((s.rip,i,data) :: log) t

theorem vectors (accept : Contains child (VectorSchedule ctx)) (g : Rights ctx s)
    (h : Entrance.Sum.VectorCopy.Walk ctx.place s e t) : Flow ctx child s e t := by
  induction h with
  | nil => exact .nil g
  | @step s t i log data live fetched form grants _ ih =>
    have rest := ih ⟨g.perm⟩
    have owned : CallAccess ctx.parent (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip,i,data)) g.perm (fun p h => (grants.1 p h).2)
        (fun a loc p h => (grants.2 a loc p h).2)
    refine ⟨rest.fixed.trans (form.platform live),rest.next,?_,?_⟩
    · intro a hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact owned
      · exact rest.access a more
    · intro env tick m same
      let current : Cpu := {s with mem := m}
      let incoming := env.memory tick current
      have before : KeepsBorrowed ctx.parent s.mem.read incoming.read := same.trans (env.keeps tick current)
      have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
      obtain ⟨next,stepState,after⟩ := form.locality incoming live read before
      obtain ⟨out,executed,preserved⟩ := rest.run env (tick + 1) next after
      have site := (fetch_agrees (decoder := decodeChunk) before
        (fun j hj => g.perm.exec _ (ctx.place.text.code j hj).2)).trans fetched
      have one : VectorSchedule ctx env tick current [(s.rip,i,data)] {X86.step i s with mem := next} := by
        refine .step live site (form.overlay m) grants ?_
        change VectorSchedule ctx env (tick+1) (X86.step i {s with mem := incoming}) [] _
        rw [stepState]
        exact .nil _ _
      exact ⟨out,.append (.call (accept env one)) executed,preserved⟩

#print axioms vectors
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
