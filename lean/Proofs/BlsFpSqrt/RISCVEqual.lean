import Proofs.BlsFpSqrt.RISCVFailureTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  code : out.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem observed_result {base : Addr} (c : Invocation base) {serial out : CPU}
    (result : SerialResult c serial) (same : BorrowAgreement (scope base c.cpu).protected serial out)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → serial.reg r = c.cpu.reg r) : Result c out := by
  have output : ReadSame out.mem serial.mem (outputArea c.cpu) :=
    fun p inside => (same.memory p (.inr (.inl inside))).symm
  have words := output.limbs c.output.extent (by change 48 ≤ 48; decide)
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, ?_, (regs _).trans result.code, same.pc.symm.trans result.pc, (regs _).trans result.stack,
    fun i => (regs _).trans (result.saved i), fun r h => (regs _).trans (platform r h),
    fun p held stack out => (same.memory p held).symm.trans (result.frame p stack out)⟩
  · intro n found
    rw [words]
    exact result.value n found
  · intro failed p inside
    exact (output p inside).trans (result.failure failed p inside)

private theorem run_scheduled {base : Addr} (c : Invocation base) (env : c.Environment)
    {serial : CPU} {events : List (List Access)} (run : Native base c.cpu events serial)
    (result : SerialResult c serial) (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → serial.reg r = c.cpu.reg r) :
    ∃ out, SailExecution c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have rights := run.borrowed c.permissions
  have place := c.placement env.ram
  obtain ⟨out, scheduled, same⟩ := run.schedule env.schedule place rights 0 c.cpu (BorrowAgreement.refl _ _)
  obtain ⟨final, actual, agrees, stable⟩ := scheduled.to_sail place rights env.board env.initial
  refine ⟨out, ⟨final, actual, agrees, stable⟩, observed_result c result same platform, ?_⟩
  intro e he a ha
  obtain ⟨access, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he access member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := SailExecution
  costed := fun c env profile events out cost => SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_sqrt

def ScheduledFailure : Prop :=
  ∀ {base : Addr} (c : Invocation base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, SailExecution c env events out ∧ Result c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p

def requirements : Stateless.Requirements :=
  { specification.requirements with referenceAndSafety := specification.Complete ∧ ScheduledFailure }

private theorem base_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, result, _, platform, _⟩ := paired self
    obtain ⟨out, run, value, grants⟩ := run_scheduled c env path result platform
    exact ⟨out, events, run, count, value, grants⟩
  · intro base c d envS envT known profile
    obtain ⟨_, _, events, _, pathS, pathT, resultS, resultT, platformS, platformT⟩ := paired known
    obtain ⟨outS, runS, _, _⟩ := run_scheduled c envS pathS resultS platformS
    obtain ⟨outT, runT, _, _⟩ := run_scheduled d envT pathT resultT platformT
    exact ⟨outS, outT, events, _, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

theorem equal : Stateless.Equal requirements := by
  refine ⟨⟨base_equal.referenceAndSafety, ?_⟩, base_equal.concurrentExecution,
    base_equal.publicControlAndAddresses, base_equal.permittedDisclosures,
    base_equal.instructionTiming, base_equal.leafAndEffects⟩
  intro base c env no
  have failed : accepted c.cpu = false := by simp [accepted, no]
  obtain ⟨_, events, bound, native, result, platform, footprint⟩ := failure_paired c failed
  obtain ⟨out, scheduled, value, _⟩ := run_scheduled c env native result platform
  exact ⟨out, events, scheduled, value, bound, footprint⟩

#print axioms equal

end bls_fp_sqrt
end Crypto.BlsFpSqrt.RISCV64
