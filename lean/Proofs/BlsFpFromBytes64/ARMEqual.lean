import Proofs.BlsFpFromBytes64.ARMTrace
import Proofs.BlsFpFromBytes64.ARMPlatform

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

private theorem dispatch_count {base : Word} {i : Stage} {s : State} {events : List InstructionObservation}
    (trace : DispatchTrace base i s events) : events.length = i.arguments.length + 1 := by
  obtain ⟨_, args, rfl⟩ := trace
  simp [args.event_count]

private theorem product_count {base : Word} {i : MulSite} {s : State} {events : List InstructionObservation}
    (trace : MulTrace base i s events) : events.length = i.stage.arguments.length + 452 := by
  obtain ⟨_, _, head, tail, rfl⟩ := trace
  rw [List.length_append, dispatch_count head, tail.event_count, BlsFpMul.ARM64.stepCount]

theorem transcript_count {base : Word} {s : State} {events : List InstructionObservation}
    (trace : Transcript base s events) : events.length = 986 := by
  obtain ⟨_, _, body, final, rfl⟩ := trace
  obtain ⟨_, _, _, _, init, first, second, last, _, _, _, _, rfl⟩ := body
  obtain ⟨_, _, captureReplay, loadReplay, rfl⟩ := init
  obtain ⟨_, _, prep, addReplay, rfl⟩ := last
  simp only [List.length_append, captureReplay.event_count, loadReplay.event_count,
    product_count first, product_count second, dispatch_count prep, addReplay.event_count, final.event_count]
  decide +kernel

structure Result {base : Word} (c : Invocation base) (s : State) : Prop where
  value : (readWords s.mem (output c.cpu).base).value = representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  pc : s.pc = c.cpu.readReg64 .lr
  sp : s.sp = c.cpu.sp
  live : s.status = .Running
  savedRegs : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : s.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ s.vregs = c.cpu.vregs ∧
    s.fpsr = c.cpu.fpsr ∧ s.tpidrEl0 = c.cpu.tpidrEl0
  memoryFrame : ∀ p, (scopeAt base c.cpu).protected p → ¬ (scopeAt base c.cpu).exclusive p →
    s.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Word} (c : Invocation base) {serial out : State}
    (model : Completed c serial) (preserved : RegisterFrame platform c.cpu serial)
    (stateEq : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem) :
    Result c out := by
  have regs (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 r) stateEq).symm
  have words : readWords serial.mem (output c.cpu).base = readWords out.mem (output c.cpu).base :=
    read_field_agree _ c.outputValid (fun p h => cells p (.inr (.inl h)))
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.value words).symm.trans model.value,
    (congrArg State.pc stateEq).symm.trans model.pc, (congrArg State.sp stateEq).symm.trans model.sp,
    (congrArg State.status stateEq).symm.trans model.live, fun r => (regs _).trans (model.savedRegs r),
    ⟨(regs .x18).trans (preserved.regs 18#5 (by decide)), (congrArg State.vregs stateEq).symm.trans preserved.vectors,
      (congrArg State.fpsr stateEq).symm.trans preserved.fpsr,
      (congrArg State.tpidrEl0 stateEq).symm.trans preserved.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans
      (model.context.cells p (fun h => outside (.inl h)) (fun h => outside (.inr h)))⟩

private theorem checked_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Transcript base c.cpu events ∧ LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      Result c out ∧ ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path, result, transcript⟩ := serial_run c
  obtain ⟨out, schedule, state, cells⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, transcript, schedule, transport c result (completed_platform c.cpu) state cells, path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 986
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp_from_bytes64

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, transcript, schedule, result, rights⟩ := checked_call c env
    exact ⟨out, events, schedule, (transcript_count transcript).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, traceA, scheduleA, _, _⟩ := checked_call a envA
    obtain ⟨outB, f, traceB, scheduleB, _, _⟩ := checked_call b envB
    rw [← public_trace a b same traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

end bls_fp_from_bytes64
end Crypto.BlsFpFromBytes64.ARM64
