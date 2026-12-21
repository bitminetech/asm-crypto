import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomRound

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

open Crypto.Kzg.FrMul.X86_64 (Invocation ScheduledExecution)
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (Ready)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool} {i : Nat}

inductive Multiplying (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | mul {i x e y} (p : Bool)
      (run : ScheduledExecution (WeightStage.target ctx p) ctx.auth env i x e y) :
      Multiplying ctx env i x e y

theorem multiply {c : Invocation (WeightStage.target ctx p)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (same : c.authority = ctx.auth) (run : Multiply.Run c ops) :
    Flow ctx child c.cpu ops (Multiply.out c.cpu) := by
  have path := run.path
  have text := c.codeRights
  rw [same] at path text
  refine ⟨stable_of_platform path.platform,
    ⟨g.perm,g.text⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m eq
  obtain ⟨n,way,held⟩ := path.scheduled env g.perm
    (fun j hj => g.perm.exec _ (text.code j hj).2) tick m eq
  exact ⟨n,.call (accept env (.mul p way)),held⟩

theorem jumpWeight {n : Nat} (g : Rights ctx s) (h : WeightStage.Exit ctx r n i p s) :
    Flow ctx child s (WeightStage.jumpLog p s) (WeightStage.next p s) :=
  .wrapper g h.jump.run

#print axioms jumpWeight

attribute [local irreducible] Multiply.out

theorem weights {tr : WeightStage.Trace}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (run : WeightStage.Run ctx v r p i s tr t) :
    Flow ctx child s tr.observations t := by
  induction run with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    cases turn with
    | mk _ guard site walk exit =>
      have front := Flow.wrapper (child := child) g guard.run
      have setup := Flow.wrapper (child := child) front.next site.enter.1
      have mul := multiply (p := p) accept setup.next site.authority walk
      have back := jumpWeight (child := child) mul.next exit
      exact (((front.append setup).append mul).append back).append (ih back.next)

theorem seed {tr : Seed.Trace} {a : Batch}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (run : Seed.Run ctx v r a s tr t) :
    Flow ctx child s tr.observations t := by
  cases run with
  | empty _ guard _ => exact .wrapper g guard.run
  | filled _ guard copy loop =>
    have front := Flow.wrapper (child := child) g guard.run
    have init := Flow.wrapper (child := child) front.next copy.run
    exact (front.append init).append (weights accept init.next loop.run)

#print axioms multiply
#print axioms weights
#print axioms seed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
