import Proofs.KzgVerifyBlobKzgProof.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions acceleratedKeySHAEnvironment fetch_same_cells)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Wrapper.Follow (CapacityStep capacityOp Literal capacity_effect literalAccess sized)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {base : Address} {sc : BorrowScope} {s t u : State} {e f : List InstructionObservation}

open Crypto.ARM64.SHA (Event ObservedSteps Footprint)
open Crypto.Kzg.Challenge.ARM64 (Computing)
variable {img : Crypto.Kzg.Challenge.ARM64.Image}

theorem sha_realized {events : List Event} (fast : img.fast = true) (g : ScopedPermissions sc s.mem)
    (h : ObservedSteps (hashAddress base img) s t events true) (live : t.status = .Running) :
    Realized base sc s (events.map Event.observation) t := by
  have limits := h.directional_of_permissions live g.execute g.read g.write
  have allowed (ev : Event) (hit : ev ∈ events) : CallAccess sc (observedAccessEvent ev.observation) := by
    obtain ⟨code,data⟩ := limits ev hit
    refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    · rintro _ (⟨i,hi,rfl⟩|⟨a,ha,read,i,hi,rfl⟩)
      · exact code i hi
      · simpa only [read,Bool.false_eq_true,if_false] using data a ha i hi
    · rintro _ ⟨a,ha,write,i,hi,rfl⟩
      simpa only [write,if_true] using data a ha i hi
  have inside : Footprint sc.protected events := by
    intro ev member
    have own := allowed ev member
    refine ⟨fun i hi => own.1 _ (.inl ⟨i, hi, rfl⟩), ?_⟩
    intro a mem i hi
    cases kind : a.write
    · exact own.1 _ (.inr ⟨a, mem, kind, i, hi, rfl⟩)
    · exact .inr (own.2.1 _ ⟨a, mem, kind, i, hi, rfl⟩)
  refine ⟨g.transport (fun p => (Crypto.Kzg.Challenge.ARM64.Accelerated.grants h p).1),?_,?_⟩
  · intro x hit
    obtain ⟨ev,member,rfl⟩ := List.mem_map.mp hit
    exact allowed ev member
  · intro env fp tick x cpu cells
    obtain ⟨y,ran,regs,mem⟩ := h.run_scheduled inside (acceleratedKeySHAEnvironment env) tick x cpu cells
    refine ⟨y,.sha (trace := events) img fast ?_,regs,mem⟩
    simp only [Crypto.ARM64.SHA.runScheduledFramed,ran,Option.map_some]

theorem hash_realized (g : ScopedPermissions sc s.mem) (h : Hashing base s e t) :
    Realized base sc s e t := by
  cases h with
  | pass img c path =>
    obtain ⟨before,after,mid,rfl,computing,finish⟩ := path.path
    have live : mid.status = .Running := by cases finish <;> assumption
    have a : Realized base sc c.cpu before mid := by
      cases computing with
      | scalar _ run => exact .scalar g (place (.hash img) (fun _ => rfl) run)
      | accelerated fast init run =>
        have head : Realized base sc _ _ _ := .scalar g (place (.hash img) (fun _ => rfl) init)
        exact head.append (sha_realized fast head.perm run live)
    exact a.append (.scalar a.perm (place (.hash img) (fun _ => rfl) finish))

theorem Scheduled.preservesFPCR {env : BorrowEnvironment sc (fun _ => True)}
    {tick : Nat} {before after : Machine} {step advance}
    (frames : HardwareFPCRFrames step)
    (capacity : ∀ c s t, step (capacityOp c) s t → t.fpcr = s.fpcr)
    (ambient : ∀ t s, (advance t s).fpcr = s.fpcr)
    (run : Scheduled base env step advance tick before e after) : after.fpcr = before.fpcr := by
  induction run with
  | scalar ran => exact ran.preservesFPCR frames ambient
  | capacity _ ran => exact (capacity _ _ _ ran).trans (ambient _ _)
  | append _ _ left right => exact right.trans left
  | sha _ _ ran =>
    unfold Crypto.ARM64.SHA.runScheduledFramed at ran
    obtain ⟨⟨out,trace⟩,_,eq⟩ := Option.map_eq_some_iff.mp ran
    exact (congrArg Crypto.ARM64.CallFrame.State.fpcr (Prod.mk.inj eq).1).symm

#print axioms sha_realized
#print axioms hash_realized
#print axioms Scheduled.preservesFPCR

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
