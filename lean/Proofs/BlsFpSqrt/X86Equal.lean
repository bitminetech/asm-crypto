import Proofs.BlsFpSqrt.X86FailureTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)


private theorem scheduled_result {base : Val} (c : Invocation base) {out : Cpu} (memory : Mem)
    (onScope : KeepsBorrowed (scope base c.cpu) out.mem.read memory.read) (serial : SerialResult c out) :
    ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
      memory.read p = c.cpu.mem.read p :=
  fun p inside stack output => (onScope p inside).trans (serial.frame p stack output)

-- The scheduler can replace cells outside the protected regions.
structure ObservedResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  code : out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {out : Cpu} {events : List Event} (path : Native c c.cpu events out) (serial : SerialResult c out) :
    ∃ actual, Scheduled c env 0 c.cpu events actual ∧ ObservedResult c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨memory, run, held⟩ := path.scheduled env 0 c.cpu.mem (fun _ _ => rfl)
  have outSame := limbs_kept out.mem memory (outputArea c.cpu) c.outputValid
    (by change 48 ≤ 48; decide) (fun p inside => held p (.inr (.inr inside)))
  refine ⟨_, run, ⟨?_, ?_, serial.code, serial.pc, serial.stack, serial.live, serial.preserved,
    path.platform, scheduled_result c memory held serial⟩, path.borrowed⟩
  · intro n answer
    change (readLimbs memory (outputArea c.cpu).base).value = n
    rw [outSame]
    exact serial.value n answer
  · intro fail p inside
    exact (held p (.inr (.inr inside))).trans (serial.failure fail p inside)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := ObservedResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => Scheduled c env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled c env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp_sqrt

def ScheduledFailure : Prop :=
  ∀ {base : Val} (c : Invocation base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, Scheduled c env 0 c.cpu events out ∧ ObservedResult c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p

def requirements : Stateless.Requirements :=
  { specification.requirements with referenceAndSafety := specification.Complete ∧ ScheduledFailure }

private theorem base_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    have own : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := paired own
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value,
      fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := paired shared
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, trace.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

theorem equal : Stateless.Equal requirements := by
  refine ⟨⟨base_equal.referenceAndSafety, ?_⟩, base_equal.concurrentExecution,
    base_equal.publicControlAndAddresses, base_equal.permittedDisclosures,
    base_equal.instructionTiming, base_equal.leafAndEffects⟩
  intro base c env no
  have failed : accepted c.cpu = false := by simp [accepted, no]
  obtain ⟨out, events, native, value, bound, footprint⟩ := failure_paired c failed
  obtain ⟨actual, scheduled, facts, _⟩ := realize c env native value
  exact ⟨actual, events, scheduled, facts, bound, footprint⟩

#print axioms equal

end bls_fp_sqrt
end Crypto.BlsFpSqrt.X86_64
