import Proofs.KzgVerifyCellKzgProofBatch.ARMPlatform
import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationEvents
import Proofs.KzgVerifyBlobKzgProof.ARMAmbient
import Proofs.KzgVerifyImpl.ARMFixed

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State
abbrev Log := Events

structure Context where
  place : Entrance.Blocks.Context
  parent : BorrowScope

def code (ctx : Context) (_ : Unit) := Calls.program .verify ctx.place.base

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
  fixed : Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t
  next : Rights ctx t
  access : ∀ a ∈ e, Crypto.Baseline.CallAccess ctx.parent (observedAccessEvent a)
  run : ∀ (env : BorrowEnvironment ctx.parent (fun _ => True)) (fp : BitVec 32) (tick : Nat) (x : State),
    CPUProjection s = CPUProjection x → SameCellsOn ctx.parent.protected s.mem x.mem →
    ∃ y, Scheduled ctx child env tick ⟨x,fp⟩ e ⟨y,fp⟩ ∧ CPUProjection t = CPUProjection y ∧
      SameCellsOn ctx.parent.protected t.mem y.mem

variable {child : Extension ctx}

theorem Flow.append (p : Flow ctx child s e t) (q : Flow ctx child t f u) :
    Flow ctx child s (e ++ f) u := by
  refine ⟨p.fixed.trans q.fixed,q.next,fun a hit => (List.mem_append.mp hit).elim (p.access a) (q.access a),?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,left,regs,cells⟩ := p.run env fp tick x cpu mem
  obtain ⟨z,right,r,w⟩ := q.run env fp (tick + e.length) y regs cells
  exact ⟨z,.append left right,r,w⟩

theorem Flow.linked {α : Type} {images : α → Arm64.Program}
    (g : Rights ctx s) (fixed : Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t)
    (path : LinkedExecution images s e t)
    (accept : ∀ env {i x y}, FramedSchedule images env modelStep (modelEnvironment env) i x e y →
      Scheduled ctx child env i x e y) :
    Flow ctx child s e t := by
  have access := path.borrowed_accesses g.perm
  refine ⟨fixed,⟨g.perm.transport path.keeps_permissions⟩,access,?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,way,regs,cells⟩ := path.scheduled_owned env access tick x cpu mem
  exact ⟨y,accept env (lift_schedule way fp),regs,cells⟩

theorem Flow.wrapper (g : Rights ctx s) (path : Entrance.Blocks.Path ctx.place s ops t) :
    Flow ctx child s ops t :=
  Flow.linked g (Fixed.of_full (Entrance.Blocks.platform path)) path
    (fun _ {_ _ _} h => .wrapper h)

#print axioms Flow.append
#print axioms Flow.linked
#print axioms Flow.wrapper
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
