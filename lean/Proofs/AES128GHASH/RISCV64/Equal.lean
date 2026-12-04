import Proofs.AES128GHASH.RISCV64.ScheduledSail
import Proofs.HMACSHA256.BorrowedNative

namespace AES128GHASH.RV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)

structure Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (callScope base call.cpu).protected
  event : Nat → Machine × CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess (callScope base call.cpu) (event tick state)

theorem Replay.observations_eq {base : Addr} {s out : CPU} {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base s ops events out) : events = observations ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => simp only [observations, ih]

attribute [local irreducible] runCall

set_option maxHeartbeats 1200000 in
private theorem scheduled_result {base : Addr} (call : Invocation base) {target : CPU} {m : Machine}
    (same : BorrowAgreement (callScope base call.cpu).protected (runCall call.cpu) target)
    (agrees : StateAgrees m target) (system : SystemRegistersAgree call.machine m) :
    Result call target m := by
  let serial := runCall call.cpu
  have result := run_call_correct call
  have regs (r : Reg) : target.reg r = serial.reg r := by
    have known : serial.regs = target.regs := same.registers
    unfold CPU.reg
    rw [known]
  have y : fullWords target.mem (stateRegion call.cpu).base = fullWords serial.mem (stateRegion call.cpu).base := by
    apply read_word_source_agreement
    intro i within
    let byte := (stateRegion call.cpu).base + BitVec.ofNat 64 i
    have owned : (stateRegion call.cpu).Contains byte :=
      caller_region_contains_offset _ call.stateValid i within
    have held : (callScope base call.cpu).protected byte := .inr (.inl owned)
    exact (same.memory byte held).symm
  refine ⟨same.pc.symm.trans result.returned, (regs 2#5).trans result.stack, ?_, agrees, system, ?_, ?_⟩
  · intro r kept
    exact (regs r).trans (result.saved r kept)
  · rw [y]
    exact result.output
  · intro p held awayStack awayY
    exact (same.memory p held).symm.trans (result.frame p held awayStack awayY)

theorem scheduled_ghash {base : Addr} (call : Invocation base) (env : Environment call) :
    ∃ final target events,
      ScheduledSail env.schedule 0 call.machine call.cpu (callCode (count call.cpu).toNat) events final target ∧
      events = observations (callCode (count call.cpu).toNat) call.cpu ∧
      events.length = (callCode (count call.cpu).toNat).length ∧
      Result call target final ∧
      ∀ step ∈ events, ∀ a ∈ step, CallAccess (callScope base call.cpu) (memoryEvent a) := by
  obtain ⟨events, serial⟩ := replay_call call
  obtain ⟨final, target, run, agrees, system, borrowed⟩ := serial.scheduled_sail env.schedule
    call.permissions call.code call.executable call.fetch call.addresses 0 call.cpu
    (.refl _ _) call.board call.agreement
  exact ⟨final, target, events, run, serial.observations_eq, serial.count,
    scheduled_result call borrowed agrees system, serial.borrowed_accesses call.permissions⟩

def ghashSpecification : BorrowedNative where
  State := Machine × CPU
  Event := List Access
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {base} call => callScope base call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.allowed tick state
  result call out := Result call out.2 out.1
  stepBound call := (callCode (count call.cpu).toNat).length
  scheduled call env events out :=
    ScheduledSail env.schedule 0 call.machine call.cpu (callCode (count call.cpu).toNat) events out.1 out.2
  costed call env _ events out cost :=
    ScheduledSail env.schedule 0 call.machine call.cpu (callCode (count call.cpu).toNat) events out.1 out.2 ∧
      cost = events.length
  samePublic a b := PublicFlow entryPublicRegs a.cpu b.cpu

end AES128GHASH.RV64

namespace Crypto.AES128CTR.RISCV64.aes128_ghash

open AES128GHASH.RV64
open Crypto.Baseline

def requirements : Stateless.Requirements := ghashSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine ghashSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨machine, cpu, events, actual, _, budget, result, borrowed⟩ := scheduled_ghash call env
    refine ⟨(machine, cpu), events, actual, budget.le, result, ?_⟩
    intro event seen access member
    obtain ⟨source, localAccess, rfl⟩ := List.mem_map.mp member
    exact borrowed event seen source localAccess
  · intro base a b envA envB equalPublic _
    obtain ⟨leftMachine, leftCPU, leftEvents, leftActual, leftTrace, _, _, _⟩ := scheduled_ghash a envA
    obtain ⟨rightMachine, rightCPU, rightEvents, rightActual, rightTrace, _, _, _⟩ := scheduled_ghash b envB
    have same : leftEvents = rightEvents := leftTrace.trans ((call_trace_public equalPublic).trans rightTrace.symm)
    rw [← same] at rightActual
    exact ⟨(leftMachine, leftCPU), (rightMachine, rightCPU), leftEvents, leftEvents.length,
      ⟨leftActual, rfl⟩, ⟨rightActual, rfl⟩⟩
  · intro base call env profile events out cost actual
    exact actual.1

#print axioms equal
end Crypto.AES128CTR.RISCV64.aes128_ghash
