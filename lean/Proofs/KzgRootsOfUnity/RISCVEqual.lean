import Proofs.KzgRootsOfUnity.RISCVPaired
import Proofs.HMACSHA256.RISCV64SailCall

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)

structure PublicCall {base : Addr} {orderA orderB : Nat} {s t : CPU}
    (_ : Invocation base s orderA) (_ : Invocation base t orderB) : Prop where
  order : orderA = orderB
  stack : s.reg 2#5 = t.reg 2#5
  destination : s.reg 10#5 = t.reg 10#5
  returnAddress : s.reg 1#5 = t.reg 1#5

structure Call (base : Addr) where
  cpu : CPU
  order : Nat
  invocation : Invocation base cpu order

def symbolic : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} call => Environment base call.cpu call.order
  Profile := fun _ => List Access → Nat
  scope := fun {base} call => scope base call.cpu call.order
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun call => Result call.invocation
  stepBound call := stepBound call.order
  scheduled := fun {base} call env events out => LinkedSchedule base env.schedule 0 call.cpu events out
  costed := fun {base} call env profile events out cost =>
    LinkedSchedule base env.schedule 0 call.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => PublicCall a.invocation b.invocation

theorem ownership_events {base : Addr} {s : CPU} {order : Nat}
    {events : List (List Access)}
    (allowed : ∀ event ∈ events, ∀ a ∈ event, CallAccess (scope base s order) (memoryEvent a)) :
    ∀ event ∈ events, ∀ access ∈ event.map memoryEvent, CallAccess (scope base s order) access := by
  intro event hit access member
  obtain ⟨a, seen, rfl⟩ := List.mem_map.mp member
  exact allowed event hit a seen

theorem complete : symbolic.Complete := by
  intro base call env
  obtain ⟨_, checked⟩ := serial call.invocation
  obtain ⟨out, events, bound, native, result, rights⟩ := schedule call.invocation checked env
  exact ⟨out, events, native, bound, result, ownership_events rights⟩

theorem paired : OwnedTiming symbolic := by
  intro base a b envA envB shared profile
  rcases a with ⟨s, orderA, a⟩
  rcases b with ⟨t, orderB, b⟩
  change PublicCall a b at shared
  have same := shared.order
  subst orderB
  obtain ⟨_, _, events, pathA, pathB⟩ := paired_replay a b shared.stack shared.destination
  obtain ⟨outA, ranA, rightsA⟩ := schedule_replay a envA pathA
  obtain ⟨outB, ranB, rightsB⟩ := schedule_replay b envB pathB
  exact ⟨outA, outB, events, (events.map profile).sum, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩,
    ownership_events rightsA, ownership_events rightsB⟩

def sailTransfer : PlacedSailTransfer symbolic where
  Environment := fun {base} c => Environment base c.cpu c.order
  lower env := env
  execution := fun {_base} {c} env events out actual =>
    SailRun env.schedule 0 env.machine c.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base c env events out native rights
    have granted (e : List Access) (seen : e ∈ events) (a : Access) (owned : a ∈ e) :
        CallAccess (scope base c.cpu c.order) (memoryEvent a) :=
      rights e seen _ (List.mem_map.mpr ⟨a, owned, rfl⟩)
    exact scheduled_transfer_preserves_system native c.invocation.code env.placement c.invocation.code_held
      env.ram granted env.board env.initial

namespace kzg_roots_of_unity

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

#print axioms equal

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.RISCV64
