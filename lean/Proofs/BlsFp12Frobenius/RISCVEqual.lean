import Proofs.BlsFp12Frobenius.RISCVCount
import Proofs.BlsFp12Frobenius.RISCVSailPath
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (PlacedSailTransfer OwnedTiming frameSlot)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp12Mul (values element)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (parameters base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters base c.cpu) (event tick state)

structure ScheduledResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (output c.cpu) = reference (element c.cpu.mem (input c.cpu))
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  status : out.reg 10#5 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬ (parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 14000 in
private theorem transported {base : Addr} (c : Invocation base) {serial out : CPU}
    (result : Return c.cpu serial) (agree : BorrowAgreement (parameters base c.cpu).protected serial out) :
    ScheduledResult c out := by
  have valuesEq : values serial.mem (output c.cpu) = values out.mem (output c.cpu) := by
    apply valueLane_injective
    intro i
    rw [lane_value, lane_value]
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (lane_valid c.outputValid i)
    exact fun p h => agree.memory _ (.inr (.inl (lane_inside c.outputValid i p h)))
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, agree.registers]
  exact ⟨valuesEq.symm.trans result.value, agree.pc.symm.trans result.pc, (regs _).trans result.sp,
    fun i => (regs _).trans (result.saved i), fun r h => (regs _).trans (result.platform r h),
    (regs _).trans result.status,
    fun p held away => (agree.memory p held).symm.trans (result.frame p (fun h => away (.inr h)) (fun h => away (.inl h)))⟩

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, ScheduledPath base env.schedule 0 c.cpu events out ∧ ScheduledResult c out ∧
      Transcript c events ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters base c.cpu) a.event := by
  obtain ⟨native, events, exactPath, result, recorded⟩ := linked_return c
  obtain ⟨out, schedule, same⟩ := exactPath.scheduled c.codeBorrow env.schedule 0 c.images c.permissions (BorrowAgreement.refl _ _)
  exact ⟨out, events, schedule, transported c result same, recorded, exactPath.rights c.permissions⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Observation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := e.map Observation.event
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ScheduledResult
  stepBound := fun _ => traceCount
  scheduled := fun {base} c env events out => ScheduledPath base env.schedule 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledPath base env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem observed {base : Addr} (c : Invocation base) {events : List (List Observation)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters base c.cpu) a.event) :
    ∀ e ∈ events, ∀ access ∈ e.map Observation.event, CallAccess (parameters base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨out, events, scheduled, result, trace, rights⟩ := complete_call c env
  exact ⟨out, events, scheduled, (transcript_count trace).le, result, observed c rights⟩

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, e, pathA, _, traceA, rightsA⟩ := complete_call a envA
  obtain ⟨outB, f, pathB, _, traceB, rightsB⟩ := complete_call b envB
  rw [← transcript_public a b same traceA traceB] at pathB rightsB
  exact ⟨outA, outB, e, e.length, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, observed a rightsA, observed b rightsB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement base (parameters base c.cpu)

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailPath env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail call.codeBorrow env.placement
      (fun e he a ha => owned e he a.event (List.mem_map_of_mem ha)) env.board env.initial

namespace bls_fp12_frobenius

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.RISCV64
