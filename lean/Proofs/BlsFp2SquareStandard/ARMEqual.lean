import Proofs.BlsFp2SquareStandard.ARMTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp2SquareStandard.ARMClipped
import Proofs.BlsFp2SquareStandard.ARMFPCR

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
open Crypto.BlsFp2Mul (fieldRegion coeffs coefficientAddress coeff_valid coeff_inside read_field_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)

def LocalInvocation.Environment {base : Word} (c : LocalInvocation base) :=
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

attribute [local irreducible] complete clipped

set_option maxRecDepth 17000 in
private theorem transport {base : Word} (c : LocalInvocation base) {bare serial out : Arm64.State}
    (restored : bare = view (scopeAt base c.cpu) serial)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (result : NativeResult (clipped c) bare) : NativeResult c out := by
  have projected : CPUProjection bare = CPUProjection out := by rw [restored]; exact cpu
  have register (r : Arm64.Reg) : out.readReg64 r = bare.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projected).symm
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
  have before := result.value
  rw [clipped] at before
  change (coeffs bare.mem (layout c.cpu).output).values =
    ethlibReference (coeffs (view (scopeAt base c.cpu) c.cpu).mem (layout c.cpu).input).bytes at before
  rw [restored, coeffs_view, coeffs_view] at before
  have returns : out.pc = c.cpu.readReg64 .lr := (congrArg Arm64.State.pc projected).symm.trans
    (by simpa only [clipped] using result.returns)
  have stack : out.sp = c.cpu.sp := (congrArg Arm64.State.sp projected).symm.trans
    (by simpa only [clipped] using result.stack)
  refine ⟨(congrArg Coefficients.values words).symm.trans before, returns, stack,
    (congrArg Arm64.State.status projected).symm.trans result.live, (register _).trans result.status,
    fun i => (register _).trans (by simpa only [clipped] using result.saved i), ?_, ?_⟩
  · refine ⟨?_, (congrArg Arm64.State.vregs projected).symm.trans (by simpa only [clipped] using result.platform.vectors),
      (congrArg Arm64.State.fpsr projected).symm.trans (by simpa only [clipped] using result.platform.fpsr),
      (congrArg Arm64.State.tpidrEl0 projected).symm.trans (by simpa only [clipped] using result.platform.threadPointer)⟩
    intro r allowed
    exact (register _).trans (by simpa only [clipped] using result.platform.regs r allowed)
  · exact fun addr held excluded => (cells addr held).symm.trans (frame addr excluded)

def Executed {base : Word} (c : LocalInvocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (Image.program · base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, Path base c.cpu events serial ∧
      (∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)

private theorem checked_call {base : Word} (c : LocalInvocation base) (env : c.Environment) :
    ∃ events out, CallRun base (clipped c).cpu events ∧ Executed c env events out ∧
      NativeResult c out ∧ ∀ event ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent event) := by
  obtain ⟨events, execution, result, route, _⟩ := full_run (clipped c)
  have start : (clipped c).cpu = view (scopeAt base c.cpu) c.cpu := by rw [clipped]
  have access := execution.borrowed_accesses (by rw [start]; exact view_scoped _ _)
  obtain ⟨serial, actual, restored, frame⟩ := restore_linked_path execution c.cpu start
  obtain ⟨out, scheduled, cpu, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨events, out, route, ⟨scheduled, scheduledFPCR scheduled, serial, actual, frame⟩,
    transport c restored cpu cells frame result, access⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := LocalInvocation
  Environment := LocalInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NativeResult
  stepBound := fun _ => stepCount
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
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
    have projected : SamePublic (clipped a).cpu (clipped b).cpu := by
      change SamePublic a.cpu b.cpu at same
      constructor
      · simpa only [clipped, Crypto.BlsFp12Mul.ARM64.view_pc] using same.pc
      · simpa only [clipped, Crypto.BlsFp12Mul.ARM64.view_sp] using same.stack
      · simpa only [clipped, Crypto.BlsFp12Mul.ARM64.view_reg] using same.input
      · simpa only [clipped, Crypto.BlsFp12Mul.ARM64.view_reg] using same.output
      · simpa only [clipped, Crypto.BlsFp12Mul.ARM64.view_reg] using same.link
    rw [← public_trace (clipped a) (clipped b) projected routeA routeB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp2_square
end Crypto.BlsFp2SquareStandard.ARM64
