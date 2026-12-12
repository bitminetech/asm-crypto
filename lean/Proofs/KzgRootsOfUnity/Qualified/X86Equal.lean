import Proofs.KzgRootsOfUnity.Qualified.X86Paired
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess Environment byteView)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Val) where
  cpu : Cpu
  order : Nat
  invocation : Invocation base cpu order

def samePublic {base : Val} (a b : Call base) : Prop :=
  a.order = b.order ∧ a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧
    a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧ a.cpu.regs.get .rsi = b.cpu.regs.get .rsi ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (scope base c.cpu c.order)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu c.order
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env tick state := env.event tick state
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c out => Result c.invocation out ∧ TableContract (byteView out.mem) (c.cpu.regs.get .rsi) c.order
  stepBound := fun c => stepBound c.order
  scheduled := fun {base} c env events out => LinkedSchedule base c.invocation.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule base c.invocation.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := samePublic

namespace kzg_roots_of_unity

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, bound, native, result, rights⟩ := verified_schedule c.invocation env
    exact ⟨out, events, native, bound, ⟨result, prefix_contract result.written⟩, fun e seen _ member =>
      (List.mem_singleton.mp member).symm ▸ rights e seen⟩
  · intro base a b envA envB shared profile
    rcases a with ⟨s, orderA, a⟩
    rcases b with ⟨t, orderB, b⟩
    change orderA = orderB ∧ _ at shared
    obtain ⟨rfl, stack, input, dest, _⟩ := shared
    obtain ⟨u, v, events, actualA, actualB⟩ := verified_paired a b envA envB stack input dest
    exact ⟨u, v, events, (events.map profile).sum, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
