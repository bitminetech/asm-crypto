import Proofs.KzgVerifyBlobKzgProof.ARMHardware
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeCompute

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


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

variable {child : Extension ctx}

open Crypto.ARM64.SHA (Event ObservedSteps Footprint)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.Kzg.Challenge.ARM64 (address text Full)
open Calculate (call)
open Dispatch (target)
local notation "Variant" => Crypto.Kzg.Challenge.ARM64.Image

def hashBase (ctx : Context) := target ctx.profile (call false) ctx.base
def evalBase (ctx : Context) := target ctx.profile (call true) ctx.base

inductive Computing (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | challenge {i x e y} (img : Variant)
      (run : FramedSchedule (text img (hashBase ctx)) env modelStep (modelEnvironment env) i x e y) :
      Computing ctx env i x e y
  | sha {tick s t trace} (img : Variant) (fast : img.fast = true)
      (run : Crypto.ARM64.SHA.runScheduledFramed (address img (hashBase ctx) .hash)
        (acceleratedKeySHAEnvironment env) (List.length trace) tick s = some (t,trace)) :
      Computing ctx env tick s (trace.map Event.observation) t
  | evaluate {i x e y}
      (run : FramedSchedule (Crypto.Kzg.Evaluate.ARM64.imageAt (evalBase ctx))
        env modelStep (modelEnvironment env) i x e y) : Computing ctx env i x e y

variable {img : Variant}

theorem sha {events : List Event} (accept : Contains child (Computing ctx))
    (fast : img.fast = true) (g : Rights ctx s)
    (h : ObservedSteps (address img (hashBase ctx) .hash) s t events true)
    (live : t.status = .Running) : Flow ctx child s (events.map Event.observation) t := by
  have limits := h.directional_of_permissions live g.perm.execute g.perm.read g.perm.write
  have allowed (ev : Event) (hit : ev ∈ events) : CallAccess ctx.parent (observedAccessEvent ev.observation) := by
    obtain ⟨code,data⟩ := limits ev hit
    refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    · rintro _ (⟨i,hi,rfl⟩|⟨a,ha,read,i,hi,rfl⟩)
      · exact code i hi
      · simpa only [read,Bool.false_eq_true,if_false] using data a ha i hi
    · rintro _ ⟨a,ha,write,i,hi,rfl⟩
      simpa only [write,if_true] using data a ha i hi
  have inside : Footprint ctx.parent.protected events := by
    intro ev member
    have own := allowed ev member
    refine ⟨fun i hi => own.1 _ (.inl ⟨i, hi, rfl⟩), ?_⟩
    intro a mem i hi
    cases kind : a.write
    · exact own.1 _ (.inr ⟨a, mem, kind, i, hi, rfl⟩)
    · exact .inr (own.2.1 _ ⟨a, mem, kind, i, hi, rfl⟩)
  refine ⟨⟨g.perm.transport (fun p => (Crypto.Kzg.Challenge.ARM64.Accelerated.grants h p).1)⟩,?_,?_⟩
  · intro x hit
    obtain ⟨ev,member,rfl⟩ := List.mem_map.mp hit
    exact allowed ev member
  · intro env fp tick x cpu cells
    obtain ⟨y,ran,regs,mem⟩ := h.run_scheduled inside (acceleratedKeySHAEnvironment env) tick x cpu cells
    refine ⟨y,.call (accept env (.sha (trace := events) img fast ?_)),regs,mem⟩
    simp only [Crypto.ARM64.SHA.runScheduledFramed,ran,Option.map_some]


theorem hash {c : Full img (hashBase ctx)} (accept : Contains child (Computing ctx))
    (g : Rights ctx c.cpu) (h : Crypto.Kzg.Challenge.ARM64.BlobRun c t e) :
    Flow ctx child c.cpu e t := by
  obtain ⟨before,after,mid,rfl,computing,finish⟩ := h.path
  have live : mid.status = .Running := by cases finish <;> assumption
  have first : Flow ctx child c.cpu before mid := by
    cases computing with
    | scalar _ run => exact .linked g run (fun env {i x y} r => accept env (.challenge img r))
    | accelerated fast init run =>
      have head := Flow.linked (child := child) g init (fun env {i x y} r => accept env (.challenge img r))
      exact head.append (sha accept fast head.next run live)
  exact first.append (.linked first.next finish (fun env {i x y} r => accept env (.challenge img r)))

theorem evaluate {c : Crypto.Kzg.Evaluate.ARM64.Call (evalBase ctx)}
    (accept : Contains child (Computing ctx)) (g : Rights ctx c.cpu)
    (h : Crypto.Kzg.Evaluate.ARM64.BlobRun c t e) :
    Flow ctx child c.cpu e t :=
  .linked g h.run (fun env {_ _ _} r => accept env (.evaluate r))

#print axioms sha
#print axioms hash
#print axioms evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
