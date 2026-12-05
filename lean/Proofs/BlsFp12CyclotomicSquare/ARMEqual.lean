import Proofs.BlsFp12CyclotomicSquare.ARMTraceTail
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul (coefficientAt coefficient_inside element values fp6_bytes_agree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree coefficientRegion
  coefficient_valid coefficient_in_full gatherFp6)

abbrev Call (base : Word) := {invocation : Invocation base // base.toNat % 4 = 0 ∧
  InSubgroup (entryValue (layout invocation.cpu) invocation.cpu.mem)}

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (parameters base c.1.cpu) (fun _ => True)

structure ScheduledResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : ∀ i, (readFp2 out.mem ((Destination.output i).address (layout c.cpu))).values =
    Crypto.BlsFp6Mul.fromFp2 (coefficients (reference (entryValue (layout c.cpu) c.cpu.mem)) i)
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (parameters base c.cpu).protected p → ¬ (parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Word} (c : Invocation base) {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (parameters base c.cpu).protected serial.mem out.mem)
    (result : Result c serial) : ScheduledResult c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have words (i : Fin 6) : readFp2 serial.mem ((Destination.output i).address (layout c.cpu)) =
      readFp2 out.mem ((Destination.output i).address (layout c.cpu)) := by
    apply fp2_bytes_agree _ _
    · rw [Destination.fp2Region_address]
      exact (Destination.output i).valid (layout_valid c)
    · intro addr inside
      rw [Destination.fp2Region_address] at inside
      exact cells addr (.inr (.inl ((Destination.output i).inside (layout_valid c) addr inside)))
  refine ⟨fun i => (congrArg BlsFp2Add.Coefficients.values (words i)).symm.trans (result.value i),
    (congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.sp cpu).symm.trans result.stack,
    (congrArg Arm64.State.status cpu).symm.trans result.live,
    fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · exact ⟨(register .x18).trans result.platform.1,
      (congrArg Arm64.State.vregs cpu).symm.trans result.platform.2.1,
      (congrArg Arm64.State.fpsr cpu).symm.trans result.platform.2.2.1,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.platform.2.2.2⟩
  · intro addr held away
    exact (cells addr held).symm.trans
      (result.outside addr (fun h => away (.inr h)) (fun h => away (.inl h)))

private theorem checked_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ serial out events, Transcript base c.1.cpu serial events ∧
      Crypto.ARM64.Linked.LinkedSchedule (Image.program base) env 0 c.1.cpu events out ∧ ScheduledResult c.1 out ∧
      ∀ event ∈ events, CallAccess (parameters base c.1.cpu) (observedAccessEvent event) := by
  obtain ⟨serial, events, path, result, transcript⟩ := ARM64.serial c.1 c.2.1 c.2.2
  obtain ⟨out, scheduled, cpu, cells⟩ := path.scheduled env c.1.permissionScope 0 c.1.cpu rfl (fun _ _ => rfl)
  exact ⟨serial, out, events, transcript, scheduled, transport c.1 cpu cells result,
    path.borrowed_accesses c.1.permissionScope⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.1.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => ScheduledResult c.1
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => Crypto.ARM64.Linked.LinkedSchedule (Image.program base) env 0 c.1.cpu events out
  costed := fun {base} c env _ events out cost => Crypto.ARM64.Linked.LinkedSchedule (Image.program base) env 0 c.1.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.1.cpu b.1.cpu

namespace bls_fp12_cyclotomic_square

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_, out, events, trace, schedule, result, access⟩ := checked_call c env
    exact ⟨out, events, schedule, (transcript_count trace).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, outA, e, traceA, scheduleA, _, _⟩ := checked_call a envA
    obtain ⟨_, outB, f, traceB, scheduleB, _, _⟩ := checked_call b envB
    rw [← transcript_public a.1 b.1 same traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp12_cyclotomic_square
end Crypto.BlsFp12CyclotomicSquare.ARM64
