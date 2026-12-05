import Proofs.KzgRootsOfUnity.X86Paired
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Val) where
  cpu : Cpu
  order : Nat
  invocation : Invocation base cpu order

def samePublic {base : Val} (a b : Call base) : Prop :=
  a.order = b.order ∧ a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧ a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun c => Environment c.invocation
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu c.order
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env tick state := env.event tick state
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.invocation
  stepBound := fun c => stepBound c.order
  scheduled := fun {base} c env events out => LinkedSchedule base c.invocation.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.invocation.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := samePublic

namespace kzg_roots_of_unity

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_, actual⟩ := serial c.invocation
    obtain ⟨out, events, bound, native, result, rights⟩ := schedule c.invocation actual env
    exact ⟨out, events, native, bound, result, fun e seen acc member =>
      (List.mem_singleton.mp member).symm ▸ rights e seen⟩
  · intro base a b envA envB shared _
    rcases a with ⟨s, orderA, a⟩
    rcases b with ⟨t, orderB, b⟩
    change orderA = orderB ∧ _ at shared
    obtain ⟨rfl, stack, destination, _⟩ := shared
    obtain ⟨_, _, events, pathA, pathB⟩ := paired_replay a b stack destination
    obtain ⟨u, actualA, _⟩ := schedule_replay a envA pathA
    obtain ⟨v, actualB, _⟩ := schedule_replay b envB pathB
    exact ⟨u, v, events, events.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩

#print axioms equal

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.X86_64
