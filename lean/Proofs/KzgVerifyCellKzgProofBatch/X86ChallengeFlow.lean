import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial
import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeOuter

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

open Crypto.Kzg.CellChallenge.X86_64 (Image SerialCall WideExecution WideStart)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Enough prefixFamily)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs (stationary)
open Entrance.Challenge (Invocation Delivery target)
open private extend from Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect

inductive Computing (ctx : Context) (img : Crypto.Kzg.CellChallenge.X86_64.Image) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | setup {i x e y} (run : LinkedSchedule
      (Entrance.Challenge.family (Calls.bytes ctx.place.adx .verify) ctx.place.base)
      ctx.place.auth env i x e y) : Computing ctx img env i x e y
  | guard {i x e y} (c : Enough img (target ctx.place))
      (run : LinkedSchedule (prefixFamily (target ctx.place)) c.authority env i x e y) :
      Computing ctx img env i x e y
  | challenge {i e y} (c : Enough img (target ctx.place)) (m : Mem)
      (agree : KeepsBorrowed ctx.parent c.body.cpu.mem.read m.read)
      (run : WideExecution (c := c.body) ⟨env,i,m,agree⟩ e y) :
      Computing ctx img env i {c.body.cpu with mem := m} e y

variable {img : Crypto.Kzg.CellChallenge.X86_64.Image}

theorem challengeBody {c : Enough img (target ctx.place)}
    (accept : Contains child (Computing ctx img)) (g : Rights ctx c.cpu)
    (wide : Crypto.Kzg.ComputeChallenge.Delegated ctx.parent c.scope)
    (exec : SerialCall c.body e t) (res : c.Result t) :
    Flow ctx child c.cpu (c.head ++ e) t := by
  have rights : ScopedAuthority ctx.parent c.authority := extend c.body.grants wide
  have text : Held (prefixFamily (target ctx.place)) ctx.parent :=
    fun _ j hj => wide.protects _ (c.body.grants.exec _ (c.text.code j hj).2)
  have first := Flow.linked (child := child) g c.prefix.1 rights text
    (fun env {_ _ _} way => accept env (.guard c way))
  have allowed := (exec.schedule wide ⟨stationary _,0,c.body.cpu.mem,fun _ _ => rfl⟩)
  obtain ⟨_,_,_,access⟩ := allowed
  refine ⟨congrArg Prod.fst res.platform,⟨g.perm⟩,
    fun a h => (List.mem_append.mp h).elim (first.access a) (access a),?_⟩
  intro env tick m same
  obtain ⟨n,way,held⟩ := first.run env tick m same
  obtain ⟨k,run,final,_⟩ := exec.schedule wide ⟨env,tick + c.head.length,n,held⟩
  exact ⟨k,.append way (.call (accept env (.challenge c n held run))),final⟩

theorem challenge {es} {h : Invocation ctx.place l v u p ys ps es s}
    {j : Delivery img h ctx.parent}
    (accept : Contains child (Computing ctx img)) (g : Rights ctx s)
    (r : Delivery.Segment j e f t) : Flow ctx child s (e ++ f) t := by
  have front := Flow.linked (child := child) g r.setup g.perm
    (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2)
    (fun env {_ _ _} way => accept env (.setup way))
  obtain ⟨_,run,rfl⟩ := r.body
  apply front.append
  rw [← j.machine]
  exact challengeBody (c := j.child) accept (by rw [j.machine]; exact front.next) j.wide run r.result

#print axioms challengeBody
#print axioms challenge
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
