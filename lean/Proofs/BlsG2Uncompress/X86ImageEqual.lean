import Proofs.BlsG2Uncompress.X86Schedule

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

structure ImageInvocation (fast : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  resources : CallerResources fast base authority cpu

def ImageResult {fast : Bool} {base : Val} (c : ImageInvocation fast base) (out : Cpu) : Prop :=
  CallerResult c.cpu out ∧ platformState out = platformState c.cpu ∧
    ∀ p, (callerScope fast base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

def imageSpecification (fast : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := ImageInvocation fast
  Environment := fun {base} c => Environment (callerScope fast base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callerScope fast base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ImageResult
  stepBound := fun _ => instructionBound fast
  scheduled := fun {base} c env events out => LinkedSchedule (completedFamily fast base) c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (completedFamily fast base) c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => CallerPublic a.cpu b.cpu

private theorem image_equal (fast : Bool) : Stateless.Equal (imageSpecification fast).requirements := by
  refine (imageSpecification fast).equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, out, _, left, _, count⟩ :=
      caller_all_bounded c.resources c.resources ⟨rfl, rfl, rfl, rfl⟩ env env
    exact ⟨out, events, left.run, count, ⟨left.result, left.platform, left.readonly⟩,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ left.access event hit⟩
  · intro base a b envA envB same profile
    obtain ⟨events, outA, outB, left, right, _⟩ :=
      caller_all_bounded a.resources b.resources same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left.run, rfl⟩, ⟨right.run, rfl⟩⟩

namespace image

def requirements : Stateless.Requirements := (imageSpecification false).requirements

theorem equal : Stateless.Equal requirements := image_equal false

#print axioms equal

end image

namespace ADX.image

def requirements : Stateless.Requirements := (imageSpecification true).requirements

theorem equal : Stateless.Equal requirements := image_equal true

#print axioms equal

end ADX.image

end Crypto.BlsG2Uncompress.X86_64
