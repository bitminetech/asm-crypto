import Proofs.BlsFpFromBytes64.ARMTrace
import Proofs.Ed25519ScalarReduce.ARMOwned
import Proofs.BlsFpFromBytes64.ARMPlatform
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)

private theorem view_words (sc : BorrowScope) (s : State) (p : Word) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [readWords, view_mem, restricted_read64]

private theorem view_input (sc : BorrowScope) (s : State) (p : Word) :
    inputAt (view sc s).mem p = inputAt s.mem p := by
  simp only [inputAt, octets, view_mem, restricted_read8]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem code_extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
      (imageAt base i).code.length = (imageRegion base i).bytes := by
  cases i <;> exact ⟨rfl, rfl⟩

noncomputable def Caller.clipped {base : Word} (c : Caller base) : Invocation base where
  toCaller := {
    c with
    cpu := view (scopeAt base c.cpu) c.cpu
    loaded := fun i => code_view (c.loaded i) (by
      intro j fits
      exact .inl (.inl ⟨i, by
        rw [(code_extent base i).1]
        exact caller_region_contains_offset _ (c.codeValid i) j ((code_extent base i).2 ▸ fits)⟩))
    inputRead := fun p hit => restrict_byte_read (.inl (.inr (.inr hit))) (c.inputRead p hit)
    tableRead := fun t p hit => restrict_byte_read (.inl (.inr (.inl ⟨t, hit⟩))) (c.tableRead t p hit)
    stackRead := fun p hit => restrict_byte_read (.inr (.inr hit)) (c.stackRead p hit)
    outputWrite := fun p hit => restrict_byte_write (.inl hit) (c.outputWrite p hit)
    stackWrite := fun p hit => restrict_byte_write (.inr hit) (c.stackWrite p hit)
    mulModulus := (view_words _ _ _).trans c.mulModulus
    mulInverse := (restricted_read64 _ _ _).trans c.mulInverse
    addModulus := (view_words _ _ _).trans c.addModulus
    squaredValue := (congrArg Crypto.BlsFpNeg.Words.value (view_words _ _ _)).trans c.squaredValue
    cubedValue := (congrArg Crypto.BlsFpNeg.Words.value (view_words _ _ _)).trans c.cubedValue }
  permissions := view_scoped _ _


private theorem dispatch_count {base : Word} {i : Stage} {s : State} {events : List InstructionObservation}
    (trace : DispatchTrace base i s events) : events.length = i.arguments.length + 1 := by
  obtain ⟨_, args, rfl⟩ := trace
  simp [args.event_count]

private theorem product_count {base : Word} {i : MulSite} {s : State} {events : List InstructionObservation}
    (trace : MulTrace base i s events) : events.length = i.stage.arguments.length + 457 := by
  obtain ⟨_, _, head, tail, rfl⟩ := trace
  rw [List.length_append, dispatch_count head, tail.event_count, BlsFpMul.ARM64.StandardCall.stepCount]

theorem transcript_count {base : Word} {s : State} {events : List InstructionObservation}
    (trace : Transcript base s events) : events.length = 1001 := by
  obtain ⟨_, _, body, final, rfl⟩ := trace
  obtain ⟨_, _, _, _, init, first, second, last, _, _, _, _, rfl⟩ := body
  obtain ⟨_, _, captureReplay, loadReplay, rfl⟩ := init
  obtain ⟨_, _, prep, addReplay, rfl⟩ := last
  simp only [List.length_append, captureReplay.event_count, loadReplay.event_count,
    product_count first, product_count second, dispatch_count prep, addReplay.event_count, final.event_count]
  decide +kernel

structure Result {base : Word} (c : Caller base) (s : State) : Prop where
  value : (readWords s.mem (output c.cpu).base).value = representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  status : s.readReg64 .x0 = 0
  pc : s.pc = c.cpu.readReg64 .lr
  sp : s.sp = c.cpu.sp
  live : s.status = .Running
  savedRegs : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : s.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ s.vregs = c.cpu.vregs ∧
    s.fpsr = c.cpu.fpsr ∧ s.tpidrEl0 = c.cpu.tpidrEl0
  memoryFrame : ∀ p, (scopeAt base c.cpu).protected p → ¬ (scopeAt base c.cpu).exclusive p →
    s.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Word} (c : Caller base) {before serial native out : State}
    (model : Completed c.clipped before serial)
    (preserved : RegisterFrame platform c.clipped.cpu serial)
    (restore : serial = view (scopeAt base c.cpu) native)
    (stateEq : CPUProjection native = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected native.mem out.mem)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → native.mem.cells p = c.cpu.mem.cells p) :
    Result c out := by
  have cpu : CPUProjection serial = CPUProjection out := by rw [restore]; exact stateEq
  have regs (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 r) cpu).symm
  have words : readWords out.mem (output c.cpu).base = readWords native.mem (output c.cpu).base :=
    (read_field_agree _ c.outputValid (fun p h => cells p (.inr (.inl h)))).symm
  have numeric := model.value
  change (readWords serial.mem (output c.cpu).base).value =
    representative (reference (inputAt (view (scopeAt base c.cpu) c.cpu).mem (input c.cpu).base)) at numeric
  rw [restore, view_words, view_input] at numeric
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.value words).trans numeric, (regs .x0).trans model.status,
    (congrArg State.pc cpu).symm.trans model.pc, (congrArg State.sp cpu).symm.trans model.sp,
    (congrArg State.status cpu).symm.trans model.live, fun r => (regs _).trans (model.savedRegs r),
    ⟨(regs .x18).trans (preserved.regs 18#5 (by decide)), (congrArg State.vregs cpu).symm.trans preserved.vectors,
      (congrArg State.fpsr cpu).symm.trans preserved.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans preserved.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (frame p outside)⟩

private theorem checked_call {base : Word} (c : Caller base) (env : c.Environment) :
    ∃ out events, Transcript base c.clipped.cpu events ∧ LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      Result c out ∧ ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path, result, transcript⟩ := serial_run c.clipped
  have access := path.borrowed_accesses c.clipped.permissions
  obtain ⟨native, actual, restored, frame⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, schedule, state, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, transcript, schedule, transport c result (completed_platform c.clipped.cpu)
    restored state cells frame, access⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 1001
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
    change SamePublic a.cpu b.cpu at same
    have clippedSame : SamePublic a.clipped.cpu b.clipped.cpu := by
      constructor
      · exact same.pc
      · exact same.stack
      · simpa only [Caller.clipped, view_reg] using same.source
      · simpa only [Caller.clipped, view_reg] using same.destination
      · simpa only [Caller.clipped, view_reg] using same.link
    rw [← public_trace a.clipped b.clipped clippedSame traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

end bls_fp_from_bytes64
end Crypto.BlsFpFromBytes64.ARM64
