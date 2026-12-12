import Proofs.KzgRootsOfUnity.Qualified.RISCVPaired
import Proofs.HMACSHA256.RISCV64SailCall

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)

structure PublicCall {base : Addr} {orderA orderB : Nat} {s t : CPU}
    (_ : Invocation base s orderA) (_ : Invocation base t orderB) : Prop where
  order : orderA = orderB
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  destination : s.reg 11#5 = t.reg 11#5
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
  result := fun call out => Result call.invocation out ∧ TableContract out.mem (call.cpu.reg 11#5) call.order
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
  let c := call.invocation
  obtain ⟨modeled, outcome⟩ := serial c.borrowed
  obtain ⟨events, bound, path⟩ := outcome.path
  obtain ⟨actual, out, walk, shape, scheduled, agreement, frame, rights⟩ := scheduled_owned c env path
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = actual.reg r := by unfold CPU.reg; rw [agreement.registers]
  have modelRegs (r : Crypto.RISCV64.Reg) : modeled.reg r = actual.reg r := by
    rw [shape, Crypto.BlsFp6Mul.RISCV64.view_register]
  obtain ⟨gp, tp⟩ := walk.keeps_global_registers c.code
  have table : Prefix out.mem (call.cpu.reg 11#5) call.order call.order := by
    intro i hit
    have words := Crypto.Kzg.FrPow.RISCV64.block_read_same (element (call.cpu.reg 11#5) i)
      (element_valid c.tableValid hit) (by rfl)
      (fun p inside => agreement.memory p (.inr (.inr (element_contains c.tableValid hit inside))))
    have value := outcome.written i hit
    rw [shape] at value
    rw [← words]
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.view_register,
      Crypto.P256.ModAdd.RISCV64.readLimbs, Crypto.P256.ModAdd.RISCV64.wordAt,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using value
  refine ⟨out, events, scheduled, bound, ⟨⟨?_, ?_, ?_, ?_, (regs _).trans gp, (regs _).trans tp, table, ?_⟩,
    prefix_contract table⟩, ownership_events rights⟩
  · exact agreement.pc.symm.trans ((congrArg CPU.pc shape).symm.trans outcome.pc)
  · exact (regs _).trans ((modelRegs 2#5).symm.trans outcome.stack)
  · exact (regs _).trans ((modelRegs 10#5).symm.trans outcome.status)
  · intro i
    exact (regs _).trans ((modelRegs _).symm.trans (outcome.saved i))
  · intro p held noWrite
    exact (agreement.memory p held).symm.trans (frame p noWrite)

theorem paired : OwnedTiming symbolic := by
  intro base a b envA envB shared profile
  rcases a with ⟨s, orderA, a⟩
  rcases b with ⟨t, orderB, b⟩
  change PublicCall a b at shared
  have same := shared.order
  subst orderB
  obtain ⟨_, _, events, pathA, pathB⟩ := paired_replay a.borrowed b.borrowed
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using shared.stack)
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using shared.input)
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using shared.destination)
  obtain ⟨_, outA, _, _, ranA, _, _, rightsA⟩ := scheduled_owned a envA pathA
  obtain ⟨_, outB, _, _, ranB, _, _, rightsB⟩ := scheduled_owned b envB pathB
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

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
