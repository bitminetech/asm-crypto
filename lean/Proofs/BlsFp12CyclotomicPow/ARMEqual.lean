import Proofs.BlsFp12CyclotomicPow.ARMSerial
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 850000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)

theorem Observe.Call.public_trace {base : Word} {c d : Invocation base} {events exits : List InstructionObservation}
    (same : SamePublic c.cpu d.cpu) (first : Observe.Call c events) (second : Observe.Call d exits) :
    events = exits := by
  obtain ⟨left, rfl, traceC⟩ := first.stages
  obtain ⟨right, rfl, traceD⟩ := second.stages
  have stack : (scratch c.cpu).base = (scratch d.cpu).base := by
    rw [scratch_base, scratch_base, same.stack]
  have head : headerEvents c = headerEvents d := by
    simp only [headerEvents, same.pc, same.stack, same.exponentAddress, same.exponentWord, stack]
  have ret : returnEvents c = returnEvents d := by
    simp only [returnEvents, same.exponentWord, same.returnAddress, stack]
  have rounds : left = right := by
    have top : topBit (exponent c.cpu) = topBit (exponent d.cpu) := congrArg topBit same.exponentWord
    by_cases zero : topBit (exponent c.cpu) = 0
    · have other := top.symm.trans zero
      have l : left = [] := by simpa only [if_pos zero] using traceC
      have r : right = [] := by simpa only [if_pos other] using traceD
      exact l.trans r.symm
    · have other : topBit (exponent d.cpu) ≠ 0 := fun h => zero (top.trans h)
      rw [if_neg zero] at traceC
      rw [if_neg other] at traceD
      obtain ⟨s, outS, traceC⟩ := traceC
      obtain ⟨t, outT, traceD⟩ := traceD
      rw [← top] at traceD
      exact iterations_public same traceC traceD
  rw [head, ret, rounds]
  simp only [bodyEvents, same.exponentWord, stack, same.result, same.input]

def stepBound : Nat := 387 + 63 * maxRound

private theorem header_count {base : Word} (c : Invocation base) : (headerEvents c).length = 12 := rfl
private theorem return_count {base : Word} (c : Invocation base) : (returnEvents c).length = 9 := rfl
private theorem zero_count (pc sp dst one : Word) : (zeroEvents pc sp dst one).length = 43 := rfl
private theorem positive_count (pc sp src dst : Word) : (positiveEvents pc sp src dst).length = 362 := by
  have len (n : Nat) : (moveSeries (pc+8#64) sp src dst n).length = 5 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [moveSeries, List.length_append, ih, Nat.mul_succ]; rfl
  rw [positiveEvents, List.length_append,len]; rfl
private theorem seek_count (pc sp : Word) (top : Nat) : (seekEvents pc sp top).length = 4 := rfl

theorem Observe.Call.bounded {base : Word} {c : Invocation base} {events : List InstructionObservation}
    (trace : Observe.Call c events) : events.length ≤ stepBound := by
  obtain ⟨rounds, rfl, seen⟩ := trace.stages
  simp only [List.length_append, header_count, return_count, bodyEvents]
  by_cases zero : exponent c.cpu = 0#64
  · rw [if_pos zero, List.length_append, zero_count, List.length_singleton]
    unfold stepBound
    omega
  · rw [if_neg zero, List.length_append, List.length_append, positive_count, seek_count]
    by_cases top : topBit (exponent c.cpu) = 0
    · rw [if_pos top] at seen
      subst rounds
      unfold stepBound
      simp only [List.length_nil]
      omega
    · rw [if_neg top] at seen
      obtain ⟨_, _, path⟩ := seen
      have fit := top_in_word (exponent c.cpu) zero
      have bound := (count_iterations path).trans
        (Nat.mul_le_mul_right maxRound (show topBit (exponent c.cpu) - 1 + 1 ≤ 63 by omega))
      unfold stepBound
      omega

structure ScheduledResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  pc : out.pc = c.cpu.readReg64 .lr
  sp : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : PlatformFrame c.cpu out
  status : out.readReg64 .x0 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬(parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem transport_result {base : Word} {c : Invocation base} {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cell : SameCellsOn (parameters base c.cpu).protected serial.mem out.mem) (result : NativeResult c serial) :
    ScheduledResult c out := by
  have view (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have limb (i : Fin 2) : readFp6 out.mem (coefficientAt (resultRegion c.cpu).base i) =
      readFp6 serial.mem (coefficientAt (resultRegion c.cpu).base i) := by
    apply fp6_bytes_agree _ _ (coefficient_valid c.resultValid i)
    intro p inside
    exact (cell p (.inr (.inl (coefficient_inside c.resultValid i p inside)))).symm
  have lower : readFp6 out.mem (resultRegion c.cpu).base =
      readFp6 serial.mem (resultRegion c.cpu).base := by simpa [coefficientAt] using limb 0
  have upper : readFp6 out.mem ((resultRegion c.cpu).base + 288#64) =
      readFp6 serial.mem ((resultRegion c.cpu).base + 288#64) := limb 1
  have resultCells : values out.mem (resultRegion c.cpu).base = values serial.mem (resultRegion c.cpu).base := by
    unfold values
    rw [lower, upper]
  exact ⟨resultCells.trans result.value, (congrArg Arm64.State.pc cpu).symm.trans result.pc,
    (congrArg Arm64.State.sp cpu).symm.trans result.sp, (congrArg Arm64.State.status cpu).symm.trans result.live,
    fun i => (view _).trans (result.saved i),
    ⟨(view .x18).trans result.platform.register, (congrArg Arm64.State.vregs cpu).symm.trans result.platform.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans result.platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.platform.thread⟩,
    (view _).trans result.status,
    fun p held away => (cell p held).symm.trans (result.frame p away)⟩

abbrev Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (parameters base c.cpu) (fun _ => True)

private theorem checked_call {base : Word} (c : Invocation base) (environment : Environment c) :
    ∃ out events, Crypto.ARM64.Linked.LinkedSchedule (Image.program base) environment 0 c.cpu events out ∧
      ScheduledResult c out ∧ Observe.Call c events ∧
      ∀ event ∈ events, CallAccess (parameters base c.cpu) (observedAccessEvent event) := by
  obtain ⟨native, events, run, result, trace⟩ := serial c
  obtain ⟨out, schedule, registers, cells⟩ :=
    run.scheduled environment c.permissionScope 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, schedule, transport_result registers cells result, trace,
    run.borrowed_accesses c.permissionScope⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out =>
    Crypto.ARM64.Linked.LinkedSchedule (Image.program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (Image.program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp12_cyclotomic_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, schedule, result, trace, access⟩ := checked_call c env
    exact ⟨out, events, schedule, trace.bounded, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, traceA, _⟩ := checked_call a envA
    obtain ⟨outB, f, scheduleB, _, traceB, _⟩ := checked_call b envB
    rw [← traceA.public_trace same traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp12_cyclotomic_pow
end Crypto.BlsFp12CyclotomicPow.ARM64
