import Proofs.X25519Invert.RISCV64Trace
import Proofs.X25519Invert.RISCV64Platform
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BorrowedState

namespace Crypto.X25519.Invert.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (callScope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ step state, EnvironmentAccess (callScope base call.cpu) (event step state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  value : EthLib.Base.ByteOrder.ofLE (outputWords call.cpu out).bytes = representative (inputWords call.cpu).bytes
  success : out.reg 10#5 = 0
  fieldValue : Crypto.X25519.Mul.Standard.fieldValue (outputWords call.cpu out).bytes = reference (inputWords call.cpu).bytes
  pc : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg savedRegs[i.val]! = call.cpu.reg savedRegs[i.val]!
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  outside : ∀ p, (callScope base call.cpu).protected p → ¬(fullStack call.cpu).Contains p →
    ¬(resultRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

def Invocation.Executed {base : Addr} (call : Invocation base) (env : call.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailRun env.schedule 0 env.machine call.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

private theorem transfer_result {base : Addr} (call : Invocation base)
    {serial out : CPU} (facts : NativeResult call.cpu serial)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → serial.reg r = call.cpu.reg r)
    (agreement : BorrowAgreement (callScope base call.cpu).protected serial out) : Result call out := by
  have registers (r : Reg) : out.reg r = serial.reg r := by rw [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.reg, agreement.registers]
  have word : outputWords call.cpu out = outputWords call.cpu serial := by
    unfold outputWords
    rw [memory_words_as_read, memory_words_as_read]
    apply ARM64.readWords_of_cells
    intro i hi
    have member := caller_region_contains_offset _ call.regions.outputValid i hi
    exact (agreement.memory _ (Or.inr (Or.inl member))).symm
  have value : EthLib.Base.ByteOrder.ofLE (outputWords call.cpu out).bytes = representative (inputWords call.cpu).bytes := by
    rw [word]
    exact facts.value
  refine ⟨value, (registers _).trans facts.success, ?_, agreement.pc.symm.trans facts.pc, (registers _).trans facts.stack,
    fun i => (registers _).trans (facts.saved i), fun r h => (registers _).trans (platform r h), ?_⟩
  · apply (representsInverse_iff_fieldValue _ _).mp
    change EthLib.Base.ByteOrder.ofLE (outputWords call.cpu out).bytes % Crypto.X25519.Add.modulus = _
    rw [value, representative_mod]
  · intro p held outsideStack outsideResult
    exact (agreement.memory p held).symm.trans (facts.outside p outsideStack outsideResult)

private theorem execute_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ out, call.Executed env (boundaryEvents call.cpu) out ∧ Result call out ∧
      ∀ e ∈ boundaryEvents call.cpu, ∀ a ∈ e, CallAccess (callScope base call.cpu) (memoryEvent a) := by
  obtain ⟨serial, replay, facts, _⟩ := native_inverts call.cpu call.pc call.aligned
    call.code call.code_rights call.table call.regions call.returnAligned
  let clipped := call.clipped
  obtain ⟨_, checked, _, _⟩ := native_inverts clipped.cpu clipped.pc clipped.aligned
    clipped.code clipped.code_rights clipped.table clipped.regions clipped.returnAligned
  have scope := checked.borrowed_accesses call.clippedRights
  have samePublic : PublicFlow [0#5, 2#5, 10#5, 11#5] clipped.cpu call.cpu := ⟨rfl, fun _ _ => rfl⟩
  rw [clipped.observes_public call samePublic] at scope
  obtain ⟨out, final, runs, state, system, related, visits⟩ :=
    call.schedule_replay replay env.schedule scope env.board env.initial
  exact ⟨out, ⟨final, runs, state, system⟩, transfer_result call facts (replay.keeps_platform call.code) related, visits⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} call => callScope base call.cpu
  accesses event := event.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 127000
  scheduled := Invocation.Executed
  costed := fun call env weight events out cost => call.Executed env events out ∧ cost = (events.map weight).sum
  samePublic a b :=
    PublicFlow [0#5, 2#5, 10#5, 11#5] a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace x25519_invert

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.reg 10#5, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements := by
  refine ⟨specification.equal ?_ ?_ (fun _ _ => 1) ?_, fun _ _ r => r.success⟩
  · intro base call env
    obtain ⟨out, ran, result, allowed⟩ := execute_call call env
    refine ⟨out, boundaryEvents call.cpu, ran, boundary_count call.cpu, result, ?_⟩
    intro e he access member
    obtain ⟨a, belongs, rfl⟩ := List.mem_map.mp member
    exact allowed e he a belongs
  · intro base a b envA envB same weight
    obtain ⟨outA, runA, _, _⟩ := execute_call a envA
    obtain ⟨outB, runB, _, _⟩ := execute_call b envB
    rw [← a.observes_public b same.1] at runB
    exact ⟨outA, outB, boundaryEvents a.cpu, ((boundaryEvents a.cpu).map weight).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base call env profile events out cost runs
    exact runs.1

end x25519_invert
end Crypto.X25519.Invert.RISCV64
