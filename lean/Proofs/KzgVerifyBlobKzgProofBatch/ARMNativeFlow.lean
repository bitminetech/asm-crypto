import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWrapperSchedule

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State
abbrev Log := Events

variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

abbrev Extension (ctx : Context) := BorrowEnvironment ctx.parent (fun _ => True) → Nat → Machine → Log → Machine → Prop

inductive Scheduled (ctx : Context) (child : Extension ctx) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | wrapper {i x e y} (run : FramedSchedule (code ctx) env modelStep (modelEnvironment env) i x e y) :
      Scheduled ctx child env i x e y
  | call {i x e y} (run : child env i x e y) :
      Scheduled ctx child env i x e y
  | append {i x e y f z} (left : Scheduled ctx child env i x e y)
      (right : Scheduled ctx child env (i + e.length) y f z) :
      Scheduled ctx child env i x (e ++ f) z

structure Rights (ctx : Context) (s : State) : Prop where
  perm : ScopedPermissions ctx.parent s.mem

structure Flow (ctx : Context) (child : Extension ctx) (s : State) (e : Log) (t : State) : Prop where
  fixed : ctx.profile ∈ arm64ShaCalls → Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t
  next : Rights ctx t
  access : ∀ a ∈ e, Crypto.Baseline.CallAccess ctx.parent (observedAccessEvent a)
  run : ∀ (env : BorrowEnvironment ctx.parent (fun _ => True)) (fp : BitVec 32) (tick : Nat) (x : State),
    CPUProjection s = CPUProjection x → SameCellsOn ctx.parent.protected s.mem x.mem →
    ∃ y, Scheduled ctx child env tick ⟨x,fp⟩ e ⟨y,fp⟩ ∧ CPUProjection t = CPUProjection y ∧
      SameCellsOn ctx.parent.protected t.mem y.mem

variable {child : Extension ctx}

theorem Flow.append (p : Flow ctx child s e t) (q : Flow ctx child t f u) :
    Flow ctx child s (e ++ f) u := by
  refine ⟨(fun placed => (p.fixed placed).trans (q.fixed placed)),q.next,fun a hit => (List.mem_append.mp hit).elim (p.access a) (q.access a),?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,left,regs,cells⟩ := p.run env fp tick x cpu mem
  obtain ⟨z,right,r,w⟩ := q.run env fp (tick + e.length) y regs cells
  exact ⟨z,.append left right,r,w⟩

theorem Flow.wrapper (g : Rights ctx s) (path : LinkedExecution (code ctx) s ops t) :
    Flow ctx child s ops t := by
  obtain ⟨next,allowed,run⟩ := Native.wrapper path g.perm
  refine ⟨(fun placed => Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed.of_full (platform path placed)),
    ⟨next⟩,allowed,?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,way,regs,cells⟩ := run env fp tick x cpu mem
  exact ⟨y,.wrapper way,regs,cells⟩

#print axioms Flow.append
#print axioms Flow.wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
