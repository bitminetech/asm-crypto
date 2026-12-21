import Proofs.KzgVerifyImpl.X86Ambient
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearFlow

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

open Crypto.Baseline (Region)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
variable {child : Extension ctx} {r : Region} {n i : Nat}

inductive Preparing (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | neg {i x e y} (run : Crypto.KzgFrNeg.X86_64.ScheduledExecution Crypto.KzgFrNeg.x86Instructions
      (Negate.target ctx) ctx.auth env i x e y) : Preparing ctx env i x e y
  | canon {i x e y} (v : Crypto.Kzg.FrCanonical.X86_64.Invocation (Canonical.target ctx))
      (eq : v.authority = ctx.auth) (run : Crypto.Kzg.FrCanonical.X86_64.LinkedSchedule (Canonical.target ctx)
        v.serialAuthority env i x e y) : Preparing ctx env i x e y

theorem negateScalar (accept : Contains child (Preparing ctx)) (g : Rights ctx s)
    (site : Negate.Site ctx r n i s) (run : Negate.Path ctx s ops) :
    Flow ctx child s ops (Negate.out s) := by
  unfold Negate.Path at run
  have access := run.borrowed_accesses g.perm
  refine ⟨stable_of_platform (Crypto.KzgFrNeg.X86_64.Replay.keeps_platform run),
    ⟨g.perm,g.text⟩,access,?_⟩
  intro env tick m same
  obtain ⟨out,way,held⟩ := run.scheduled env access
    (fun j hj => g.perm.exec _ (site.access.codeAccess _
      (caller_region_contains_offset _ site.access.codeExtent j hj)).2) tick m same
  exact ⟨out,.call (accept env (.neg way)),held⟩

theorem canonicalScalar {v : Crypto.Kzg.FrCanonical.X86_64.Invocation (Canonical.target ctx)}
    (accept : Contains child (Preparing ctx)) (g : Rights ctx v.cpu)
    (eq : v.authority = ctx.auth) (run : Serial v ops t) :
    Flow ctx child v.cpu ops t := by
  obtain ⟨_,_,_,path,rfl,rfl⟩ := run.path
  have rights : ScopedAuthority ctx.parent v.authority := eq.symm ▸ g.perm
  have small : ScopedAuthority ctx.parent v.serialAuthority :=
    ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
  have code (k : Crypto.Kzg.FrCanonical.X86_64.Image) (j : Nat) (hj : j < byteLength k.bytes) :
      ctx.parent.protected (k.address (Canonical.target ctx) + BitVec.ofNat 64 j) := by
    cases k
    · exact rights.exec _ (v.codeRights _ (caller_region_contains_offset _ v.codeValid j hj)).2
    · exact rights.exec _ (v.calleeRights _ (caller_region_contains_offset _ v.calleeValid j hj)).2
  refine ⟨stable_of_platform path.linked.keeps_platform,
    ⟨g.perm,g.text⟩,path.linked.borrowed_accesses small,?_⟩
  intro env tick m same
  obtain ⟨out,way,held⟩ := path.linked.scheduled env small code tick m same
  exact ⟨out,.call (accept env (.canon v eq way)),held⟩

theorem prepareDifference {tr : Delta.PrepTrace} (accept : Contains child (Preparing ctx))
    (g : Rights ctx s) (h : Delta.Prepare ctx r n i s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk e f _ _ setup ready negRun _ canonRun =>
    have front := Flow.wrapper (child := child) g setup.first.enter.1
    have one : Flow ctx child setup.first.cpu e setup.mid := by
      rw [setup.returned]
      exact negateScalar accept front.next setup.first.site negRun
    have mid := Flow.wrapper (child := child) one.next setup.second.enter.1
    have two := canonicalScalar (v := setup.second.site.child ready) accept mid.next rfl canonRun
    exact ((front.append one).append mid).append two

#print axioms negateScalar
#print axioms canonicalScalar
#print axioms prepareDifference
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
