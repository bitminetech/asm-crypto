import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomRights
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



open Crypto.BlsXmd.X86_64 (stable_of_platform)
variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

variable {child : Extension ctx}

open Crypto.X86_64 (ScheduledExecution)
open Crypto.Kzg.CellChallenge.X86_64 (recordSHA)
open Crypto.HMACSHA256.X86_64 (acceleratedSHAEnvironment)

inductive Randomizing (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | scalar {i x e y} (slow : HashStage.fast ctx = false)
      (run : ScheduledExecution (HashStage.target ctx) env i x e y) : Randomizing ctx env i x e y
  | hardware {i x y trace} (fast : HashStage.fast ctx = true)
      (run : Crypto.X86_64.SHA.runScheduled (HashStage.target ctx)
        (acceleratedSHAEnvironment env) (List.length trace) i x = some (y,trace)) :
      Randomizing ctx env i x (trace.map recordSHA) y
  | reduce {i x e y} (c : Crypto.Kzg.FrFromDigest.X86_64.Invocation (Reduction.target ctx))
      (run : Crypto.Kzg.FrFromDigest.X86_64.LinkedSchedule (Reduction.target ctx) c.serialAuthority
        env i x e y) : Randomizing ctx env i x e y

theorem randomHash {auth : Authority} {msg : Crypto.Reference.ByteList}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s) (same : auth = ctx.auth)
    (h : NativeHash.Run (HashStage.target ctx) msg auth (HashStage.fast ctx) s t e) :
    Flow ctx child s e t := by
  subst auth
  cases h with
  | scalar slow run =>
    have allowed := NativeHash.scalarAccess g.perm run
    refine ⟨stable_of_platform run.platform,
    ⟨g.perm,g.text⟩,allowed,?_⟩
    intro env tick m eq
    obtain ⟨n,path,held⟩ := run.execution.schedule env allowed tick m eq
    exact ⟨n,.call (accept env (.scalar slow path)),held⟩
  | hardware fast run =>
    obtain ⟨read,write⟩ := run.rights g.perm
    refine ⟨run.platform,
    ⟨g.perm,g.text⟩,run.access g.perm,?_⟩
    intro env tick m eq
    obtain ⟨n,path,held,_⟩ := NativeHash.schedule run env read write tick m eq
    exact ⟨n,.call (accept env (.hardware fast path)),held⟩

theorem randomReduce {site : Reduction.Grant (Reduction.target ctx) s}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s)
    (same : site.callee.authority = ctx.auth) (run : Reduction.Run site e t) :
    Flow ctx child s e t := by
  rcases site with ⟨callee,rfl⟩
  have small : ScopedAuthority ctx.parent callee.authority := same.symm ▸ g.perm
  obtain ⟨rights,text⟩ := NativeHash.reductionRights callee small
  rw [run.2]
  have path := run.1.linked
  refine ⟨stable_of_platform path.keeps_platform,
    ⟨g.perm,g.text⟩,path.borrowed_accesses rights,?_⟩
  intro env tick m eq
  obtain ⟨n,way,held⟩ := path.scheduled env rights text tick m eq
  exact ⟨n,.call (accept env (.reduce callee way)),held⟩

#print axioms randomHash
#print axioms randomReduce
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
