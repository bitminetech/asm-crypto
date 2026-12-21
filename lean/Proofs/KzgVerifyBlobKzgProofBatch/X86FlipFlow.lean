import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceFlow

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
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

inductive Flipping (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | neg {i x e y} (c : Crypto.BlsG2Neg.X86_64.Invocation (Flip.target ctx))
      (eq : c.callerAuthority = ctx.auth) (run : Crypto.BlsG2Neg.X86_64.LinkedSchedule
        (Flip.target ctx) c.authority env i x e y) : Flipping ctx env i x e y

theorem negateTwist {c : Crypto.BlsG2Neg.X86_64.Invocation (Flip.target ctx)}
    (accept : Contains child (Flipping ctx)) (g : Rights ctx c.cpu)
    (eq : c.callerAuthority = ctx.auth) (run : Flip.Serial c ops) :
    Flow ctx child c.cpu ops (Crypto.BlsG2Neg.X86_64.complete c.cpu) := by
  have rights : ScopedAuthority ctx.parent c.callerAuthority := eq.symm ▸ g.perm
  have small : ScopedAuthority ctx.parent c.authority :=
    ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
  cases run with
  | mk path =>
    refine ⟨stable_of_platform path.actual.keeps_platform,
    ⟨g.perm,g.text⟩,path.actual.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨n,way,held⟩ := path.actual.scheduled env small (fun k j hj =>
      rights.exec _ (c.callerCode _ ⟨k,Crypto.ARM64.Imported.caller_region_contains_offset _
        (c.codeExtent k) j hj⟩).2) tick m same
    exact ⟨n,.call (accept env (.neg c eq way)),held⟩

#print axioms negateTwist

theorem flipRun (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (run : Flip.Run ctx v r cfg s ops t) : Flow ctx child s ops t := by
  cases run with
  | mk site ready settings serial _ actual =>
    rw [actual]
    exact negateTwist (c := site.child ready settings) accept g rfl serial

theorem flipEntry {tr : Flip.Trace} (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (h : Flip.Enter ctx v r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk site run =>
    have front := Flow.wrapper (child := child) g site.enter.1
    exact front.append (flipRun accept front.next run)

#print axioms flipRun
#print axioms flipEntry
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
