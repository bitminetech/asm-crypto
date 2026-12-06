import Proofs.BlsFp2Square.ARMTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp2Mul (fieldRegion coeffs coefficientAddress coeff_valid coeff_inside read_field_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

def siteLength (s : Site) : Nat := (arguments s).length + 1 + (leafCode s.op).length

def stepCount : Nat := capture.length +
  siteLength .sum + siteLength .difference + siteLength .cross + siteLength .real + siteLength .imaginary +
  (callerLeave 192).length

private theorem site_length {base : Word} {site : Site} {s : Arm64.State} {events : List InstructionObservation}
    (run : SiteRun base site s events) : events.length = siteLength site := by
  obtain ⟨head, tail, one, two, rfl⟩ := run.spec
  simp only [siteLength, List.length_append, List.length_singleton, one.event_count, two.event_count]

theorem call_length {base : Word} {s : Arm64.State} {events : List InstructionObservation}
    (run : CallRun base s events) : events.length = stepCount := by
  obtain ⟨body, endObs, core, finish, rfl⟩ := run.spec
  obtain ⟨h, a, b, c, d, e, head, sum, diff, cross, real, imag, rfl⟩ := core.spec
  simp only [stepCount, List.length_append, head.event_count, site_length sum, site_length diff, site_length cross,
    site_length real, site_length imag, finish.event_count]

set_option maxRecDepth 17000 in
private theorem transport {base : Word} (c : Invocation base) {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (result : NativeResult c.toLocalInvocation serial) : NativeResult c.toLocalInvocation out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have same (i : Fin 2) : readWords serial.mem (coefficientAddress (layout c.cpu).output i) =
      readWords out.mem (coefficientAddress (layout c.cpu).output i) := by
    apply read_field_agree _ (coeff_valid _ c.outputValid i)
    intro p h
    exact cells p (.inr (.inl (coeff_inside _ c.outputValid i p h)))
  have low := same 0
  change readWords serial.mem ((layout c.cpu).output + 0#64) =
    readWords out.mem ((layout c.cpu).output + 0#64) at low
  rw [BitVec.add_zero] at low
  have words : coeffs serial.mem (layout c.cpu).output = coeffs out.mem (layout c.cpu).output :=
    congrArg₂ Coefficients.mk low (same 1)
  refine ⟨(congrArg Coefficients.values words).symm.trans result.value, (congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.sp cpu).symm.trans result.stack, (congrArg Arm64.State.status cpu).symm.trans result.live,
    fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · refine ⟨?_, (congrArg Arm64.State.vregs cpu).symm.trans result.platform.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans result.platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.platform.threadPointer⟩
    intro r allowed
    exact (register _).trans (result.platform.regs r allowed)
  · exact fun addr held excluded => (cells addr held).symm.trans (result.outside addr held excluded)

private theorem checked_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ events out, CallRun base c.cpu events ∧ LinkedSchedule base env 0 c.cpu events out ∧
      NativeResult c.toLocalInvocation out ∧ ∀ event ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent event) := by
  obtain ⟨events, execution, result, trace, _⟩ := full_run c.toLocalInvocation
  obtain ⟨out, scheduled, cpu, cells⟩ := execution.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨events, out, trace, scheduled, transport c cpu cells result, execution.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => NativeResult c.toLocalInvocation
  stepBound := fun _ => stepCount
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule base env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_square

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨events, out, route, scheduled, result, access⟩ := checked_call c env
    exact ⟨out, events, scheduled, (call_length route).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨e, outA, routeA, scheduleA, _, _⟩ := checked_call a envA
    obtain ⟨f, outB, routeB, scheduleB, _, _⟩ := checked_call b envB
    rw [← public_trace a.toLocalInvocation b.toLocalInvocation same routeA routeB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp2_square
end Crypto.BlsFp2Square.ARM64
