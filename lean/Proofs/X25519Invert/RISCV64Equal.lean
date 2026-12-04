import Proofs.X25519Invert.RISCV64Trace
import Proofs.X25519Invert.RISCV64Platform
import Proofs.HMACSHA256.BorrowedNative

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
  invertSuffix : call.cpu.mem.read16 (base + 180#64) = returnFetchSuffix
  multiplySuffix : call.cpu.mem.read16 (Routine.multiply.address base + 658#64) =
    Crypto.X25519.Mul.RISCV64.returnFetchSuffix

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  value : RepresentsInverse (inputWords call.cpu).bytes (outputWords call.cpu out).bytes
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
  refine ⟨?_, agreement.pc.symm.trans facts.pc, (registers _).trans facts.stack,
    fun i => (registers _).trans (facts.saved i), fun r h => (registers _).trans (platform r h), ?_⟩
  · rw [word]
    exact facts.value
  · intro p held outsideStack outsideResult
    exact (agreement.memory p held).symm.trans (facts.outside p outsideStack outsideResult)

private theorem execute_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ out, call.Executed env (boundaryEvents call.cpu) out ∧ Result call out ∧
      ∀ e ∈ boundaryEvents call.cpu, ∀ a ∈ e, CallAccess (callScope base call.cpu) (memoryEvent a) := by
  obtain ⟨serial, replay, facts, _⟩ := native_inverts call.cpu call.pc call.aligned
    call.code call.code_rights call.table call.regions call.returnAligned
  obtain ⟨out, final, runs, state, system, related, visits⟩ :=
    call.schedule_replay replay env.schedule env.board env.initial
  exact ⟨out, ⟨final, runs, state, system⟩, transfer_result call facts (replay.keeps_platform call.code) related, visits⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => callScope base call.cpu
  accesses event := event.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 123000
  scheduled := Invocation.Executed
  costed := fun call env _ events out cost => call.Executed env events out ∧ cost = events.length
  samePublic a b :=
    PublicFlow [0#5, 2#5, 10#5, 11#5] a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace x25519_invert

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  apply specification.equal
  · intro base call env
    obtain ⟨out, ran, result, allowed⟩ := execute_call call env
    refine ⟨out, boundaryEvents call.cpu, ran, boundary_count call.cpu, result, ?_⟩
    intro e he access member
    obtain ⟨a, belongs, rfl⟩ := List.mem_map.mp member
    exact allowed e he a belongs
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := execute_call a envA
    obtain ⟨outB, runB, _, _⟩ := execute_call b envB
    rw [← a.observes_public b same.1] at runB
    exact ⟨outA, outB, boundaryEvents a.cpu, (boundaryEvents a.cpu).length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro _
    exact ()
  · intro base call env profile events out cost runs
    exact runs.1

end x25519_invert
end Crypto.X25519.Invert.RISCV64
