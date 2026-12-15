import Proofs.BlsFp12Conjugate.ARMResult
import Proofs.BlsFp12Conjugate.ARMTrace
import Proofs.BlsFp12Conjugate.Values
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view readFp6_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

structure AmbientInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapper : (Image.wrapper.program base).CodeLoaded cpu.mem
  callee : (Image.callee.program base).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  frameAligned : stackBase cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (sourceAddr cpu).toNat % 8 = 0
  outputAligned : (targetAddr cpu).toNat % 8 = 0
  modulusAligned : (modulusRegion base).base.toNat % 8 = 0
  sourceValid : (whole (sourceAddr cpu)).Valid
  targetValid : (whole (targetAddr cpu)).Valid
  frameValid : (frameRegion cpu).Valid
  wrapperValid : (wrapperRegion base).Valid
  calleeValid : (calleeRegion base).Valid
  modulusValid : (modulusRegion base).Valid
  separate : (whole (targetAddr cpu)).Disjoint (whole (sourceAddr cpu))
  frameInput : (frameRegion cpu).Disjoint (whole (sourceAddr cpu))
  frameOutput : (frameRegion cpu).Disjoint (whole (targetAddr cpu))
  frameModulus : (frameRegion cpu).Disjoint (modulusRegion base)
  outputModulus : (whole (targetAddr cpu)).Disjoint (modulusRegion base)
  frameWrapper : (frameRegion cpu).Disjoint (wrapperRegion base)
  frameCallee : (frameRegion cpu).Disjoint (calleeRegion base)
  outputWrapper : (whole (targetAddr cpu)).Disjoint (wrapperRegion base)
  outputCallee : (whole (targetAddr cpu)).Disjoint (calleeRegion base)
  canonicalInput : (readLimbs cpu.mem (sourceAddr cpu)).canonical
  modulus : readWords cpu.mem (modulusRegion base).base = modulusWords
  readableInput : ∀ p, (whole (sourceAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  writableOutput : ∀ p, (whole (targetAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readableFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writableFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readableModulus : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true

def AmbientInvocation.Environment {base : Word} (c : AmbientInvocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private theorem readLimbs_view (sc : BorrowScope) (s : Arm64.State) (p : Word) :
    readLimbs (view sc s).mem p = readLimbs s.mem p :=
  congrArg₂ Limbs.mk (readFp6_view _ _ _) (readFp6_view _ _ _)

private theorem wrapper_code_size (base : Word) :
    (Image.wrapper.program base).code.length = 228 := by
  change (Image.wrapper.program 0).code.length = 228
  decide +kernel

private theorem callee_code_size (base : Word) :
    (Image.callee.program base).code.length = 704 := by
  change (Crypto.BlsFp6NegStandard.ARM64.program (calleeAddr base)).code.length = 704
  simp only [Crypto.BlsFp6NegStandard.ARM64.program, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
  decide +kernel

private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    live := c.live
    wrapper := code_view c.wrapper ?_
    callee := code_view c.callee ?_
    stackAligned := c.stackAligned
    frameAligned := c.frameAligned
    returnAligned := c.returnAligned
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    modulusAligned := c.modulusAligned
    sourceValid := c.sourceValid
    targetValid := c.targetValid
    frameValid := c.frameValid
    wrapperValid := c.wrapperValid
    calleeValid := c.calleeValid
    modulusValid := c.modulusValid
    shares := .inr c.separate
    frameInput := c.frameInput
    frameOutput := c.frameOutput
    frameModulus := c.frameModulus
    outputModulus := c.outputModulus
    canonicalInput := (readLimbs_view sc c.cpu _).symm ▸ c.canonicalInput
    modulus := ?_
    readableInput := fun p h => restrict_byte_read
      (.inl (.inr (.inr (.inr ⟨h, fun out => c.separate p ⟨out, h⟩⟩)))) (c.readableInput p h)
    writableOutput := fun p h => restrict_byte_write (.inl h) (c.writableOutput p h)
    readableFrame := fun p h => restrict_byte_read (.inr (.inr h)) (c.readableFrame p h)
    writableFrame := fun p h => restrict_byte_write (.inr h) (c.writableFrame p h)
    readableModulus := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readableModulus p h)
    permissions := view_scoped sc c.cpu.mem }
  · intro i within
    rw [wrapper_code_size] at within
    exact .inl (.inl (caller_region_contains_offset _ c.wrapperValid i within))
  · intro i within
    rw [callee_code_size] at within
    exact .inl (.inr (.inl (caller_region_contains_offset _ c.calleeValid i within)))
  · simpa only [view_mem, readWords, restricted_read64] using c.modulus

/-- A parent can run this child under the permissions of its own declared regions. -/
theorem scoped_entry {base : Word} (c : AmbientInvocation base) :
    ∃ d : Invocation base, d.cpu = view (scopeAt base c.cpu) c.cpu :=
  ⟨clipped c, rfl⟩

structure Result {base : Word} (c : AmbientInvocation base) (out : Arm64.State) : Prop where
  exactWords : readLimbs out.mem (targetAddr c.cpu) = conjugated (readLimbs c.cpu.mem (sourceAddr c.cpu))
  value : (readLimbs out.mem (targetAddr c.cpu)).values = ethlibReference (readLimbs c.cpu.mem (sourceAddr c.cpu)).bytes
  canonical : (readLimbs out.mem (targetAddr c.cpu)).canonical
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : Platform c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Word} {c : AmbientInvocation base} {m n : Arm64.Memory}
    (memory : SameCellsOn (scopeAt base c.cpu).protected m n) :
    readLimbs m (targetAddr c.cpu) = readLimbs n (targetAddr c.cpu) := by
  unfold readLimbs
  apply congrArg₂ Limbs.mk
  · rw [readFp6_common m, readFp6_common n]
    apply readFp6_agree _ _ _ (low_valid c.targetValid)
    exact fun p hit => memory p (.inr (.inl (held_low hit)))
  · rw [readFp6_common m, readFp6_common n]
    apply readFp6_agree _ _ _ (high_valid c.targetValid)
    exact fun p hit => memory p (.inr (.inl (held_high c.targetValid hit)))

def AmbientSchedule {base : Word} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List InstructionObservation) (out : Arm64.State) : Prop :=
  LinkedSchedule (linkedImage base) env 0 c.cpu seen out ∧
    ∃ serial, LinkedExecution base c.cpu seen serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

def stepBound : Nat := code.length + negCode.length
theorem stepBound_value : stepBound = 233 := by decide +kernel

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (path : Path c a b d) : (a ++ [instructionObservation call (prepared c.cpu)] ++ b ++ d).length ≤ stepBound := by
  simp only [List.length_append, List.length_singleton, path.prefixRun.event_count,
    path.calleeRun.event_count, path.suffixRun.event_count]
  decide +kernel

private theorem restore_result {base : Word} (c : AmbientInvocation base)
    {executed serial out : Arm64.State}
    (projection : CPUProjection executed = CPUProjection out)
    (memory : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (words : readLimbs serial.mem (targetAddr c.cpu) = conjugated (readLimbs c.cpu.mem (sourceAddr c.cpu)))
    (status : executed.readReg64 .x0 = 0#64)
    (link : executed.pc = c.cpu.readReg64 .lr)
    (stack : executed.sp = c.cpu.sp)
    (live : executed.status = .Running)
    (saved : ∀ i : Fin 12, executed.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val))
    (platform : Platform c.cpu executed) : Result c out := by
  have reg (r : Arm64.Reg) : out.readReg64 r = executed.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projection).symm
  have encoded := (output_agrees (c := c) memory).symm.trans words
  exact ⟨encoded, (congrArg Limbs.values encoded).trans (conjugated_value _ c.canonicalInput),
    encoded.symm ▸ conjugated_canonical _ c.canonicalInput, (reg _).trans status,
    (congrArg Arm64.State.pc projection).symm.trans link,
    (congrArg Arm64.State.sp projection).symm.trans stack,
    (congrArg Arm64.State.status projection).symm.trans live,
    fun i => (reg _).trans (saved i),
    ⟨(congrArg Arm64.State.vregs projection).symm.trans platform.1,
      (congrArg Arm64.State.fpsr projection).symm.trans platform.2.1,
      (congrArg Arm64.State.tpidrEl0 projection).symm.trans platform.2.2.1,
      (reg .x18).trans platform.2.2.2⟩,
    fun p held outside => (memory p held).symm.trans (frame p outside)⟩

private theorem viewed_words {base : Word} (c : AmbientInvocation base) {serial : Arm64.State}
    (projected : complete (clipped c).cpu = view (scopeAt base c.cpu) serial)
    (words : readLimbs (complete (clipped c).cpu).mem (targetAddr (clipped c).cpu) =
      conjugated (readLimbs (clipped c).cpu.mem (sourceAddr (clipped c).cpu))) :
    readLimbs serial.mem (targetAddr c.cpu) = conjugated (readLimbs c.cpu.mem (sourceAddr c.cpu)) := by
  change readLimbs (complete (clipped c).cpu).mem (targetAddr c.cpu) =
    conjugated (readLimbs (view (scopeAt base c.cpu) c.cpu).mem (sourceAddr c.cpu)) at words
  rw [projected, readLimbs_view, readLimbs_view] at words
  exact words

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem run_call {base : Word} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out early middle last,
      Path (clipped c) early middle last ∧
      let events := early ++ [instructionObservation call (prepared (clipped c).cpu)] ++ middle ++ last
      AmbientSchedule c env events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  let d := clipped c
  have p := prepared_effect d
  have child := ready_callee d p
  have done := return_from_callee child
  have fin := serial_abi p child done
  obtain ⟨a, b, e, path⟩ := actual_path d p child done fin
  have rights := path.linked.borrowed_accesses d.permissions
  obtain ⟨serial, actual, projected, frame⟩ := restore_linked_path path.linked c.cpu rfl
  obtain ⟨out, scheduled, cpu, cells⟩ := actual.scheduled_owned env rights 0 c.cpu rfl (fun _ _ => rfl)
  have cpuFinal : CPUProjection (complete d.cpu) = CPUProjection out := by
    rw [projected]
    exact cpu
  have words := viewed_words c projected (serial_words p child done fin)
  have result := restore_result c cpuFinal cells frame words fin.statusCode fin.pc fin.stack fin.live
    fin.saved (serial_platform d.cpu)
  exact ⟨out, a, b, e, path, ⟨scheduled, serial, actual, frame⟩, trace_bound path, result, rights⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := a.cpu.sp = b.cpu.sp ∧ sourceAddr a.cpu = sourceAddr b.cpu ∧
    targetAddr a.cpu = targetAddr b.cpu ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

namespace bls_fp12_conjugate

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 25000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, _, _, _, _, scheduled, bound, result, accesses⟩ := run_call c env
    exact ⟨out, _, scheduled, bound, result, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ accesses e seen⟩
  · intro base a b envA envB same _
    obtain ⟨outA, early, middle, last, routeA, scheduleA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, _, _, routeB, scheduleB, _, _, _⟩ := run_call b envB
    have agrees : SamePublic (clipped a) (clipped b) := ⟨same.1, same.2.1, same.2.2.1, same.2.2.2⟩
    rw [← public_trace agrees routeA routeB] at scheduleB
    exact ⟨outA, outB, _, _, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.ARM64
