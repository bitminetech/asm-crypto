import Proofs.KzgRootsOfUnity.ARMPaired
import Proofs.KzgRootsOfUnity.ARMSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Word) where
  cpu : State
  order : Nat
  ready : Invocation base cpu order

structure PublicCall {base : Word} (a b : Call base) : Prop where
  order : a.order = b.order
  stack : a.cpu.sp = b.cpu.sp
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

theorem paired_schedule {base : Word} {a b : Call base} (same : PublicCall a b)
    (left : Environment a.ready) (right : Environment b.ready) :
    ∃ outA outB trace,
      LinkedSchedule (imageAt base) left 0 a.cpu trace outA ∧
      LinkedSchedule (imageAt base) right 0 b.cpu trace outB := by
  obtain ⟨s, sizeA, argA⟩ := a
  obtain ⟨t, sizeB, argB⟩ := b
  obtain ⟨sameOrder, stack, destination, link⟩ := same
  change sizeA = sizeB at sameOrder
  subst sizeB
  obtain ⟨_, _, trace, _, aRun, bRun⟩ := paired argA argB stack destination link
  obtain ⟨outA, doneA, _, _⟩ := aRun.scheduled left argA.permissions 0 s rfl (fun _ _ => rfl)
  obtain ⟨outB, doneB, _, _⟩ := bRun.scheduled right argB.permissions 0 t rfl (fun _ _ => rfl)
  exact ⟨outA, outB, trace, doneA, doneB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := fun c => Environment c.ready
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu c.order
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.ready
  stepBound := fun c => stepBound c.order
  scheduled := fun {base} c env trace out => LinkedSchedule (imageAt base) env 0 c.cpu trace out
  costed := fun {base} c env profile trace out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_roots_of_unity

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, bound, ran, result, allowed⟩ := verified_schedule c.ready env
    exact ⟨out, events, ran, bound, result, fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
  · intro base a b left right same profile
    obtain ⟨outA, outB, events, ranA, ranB⟩ := paired_schedule same left right
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩

#print axioms equal

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.ARM64
