import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86PowerDrive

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


open Crypto.Kzg.FrMul.X86_64 (Invocation ScheduledExecution)

open Crypto.BlsXmd.X86_64 (stable_of_platform)
open EthLib.Cryptography.Bls (Fr)
variable {x : Fr} {i : Nat}

inductive Multiplying (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | mul {i x e y}
      (run : ScheduledExecution (Entrance.Powers.target ctx.place) ctx.place.auth env i x e y) :
      Multiplying ctx env i x e y

theorem multiply {c : Invocation (Entrance.Powers.target ctx.place)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (same : c.authority = ctx.place.auth) (run : Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.Run c e) :
    Flow ctx child c.cpu e (Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.out c.cpu) := by
  have path := run.path
  have text := c.codeRights
  rw [same] at path text
  refine ⟨stable_of_platform path.platform,
    ⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m eq
  obtain ⟨n,way,held⟩ := path.scheduled env g.perm
    (fun j hj => g.perm.exec _ (text.code j hj).2) tick m eq
  exact ⟨n,.call (accept env (.mul way)),held⟩

theorem powerPrefix (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Reach ctx.place l v u p x s i t e) : Flow ctx child s e t := by
  induction h with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (multiply (c := turn.site.child) accept enter.next rfl turn.mul)
    exact run.append (.wrapper run.next turn.tail)

theorem powers (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Execution ctx.place l v u p x s e t) : Flow ctx child s e t := by
  cases h with
  | empty _ _ run _ => exact .wrapper g run
  | full _ _ _ run _ loop =>
    have start := Flow.wrapper (child := child) g run
    cases loop with
    | finish reach _ last _ =>
      have middle := powerPrefix accept start.next reach
      exact start.append (middle.append (.wrapper middle.next last))


#print axioms multiply
#print axioms powerPrefix
#print axioms powers
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
