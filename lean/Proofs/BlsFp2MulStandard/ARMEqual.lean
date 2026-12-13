import Proofs.BlsFp2MulStandard.ARMFinish
import Proofs.BlsFp2MulStandard.ARMRegisters
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp2MulNrStandard.ARMFPCR

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_scoped code_view restrict_byte_read
  restrict_byte_write readWords_view restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp2Mul.ARM64 (readWords readWords_of_cells wordRegion values)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp2Mul.ARM64 (publicEntry)

def oneImage (base : Word) (_ : Unit) := image base

theorem linked {base : Word} {s t : Arm64.State} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (walk : Replay (image base) s ops events t)
    (allowed : ops.all localInstruction = true) : LinkedExecution (oneImage base) s events t := by
  induction walk with
  | nil _ live => exact .nil _ live
  | step live site fetched _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (routine := ()) (.localStep allowed.1) live site fetched (ih allowed.2)

set_option maxRecDepth 18000 in
private theorem image_extent (base : Word) :
    (image base).base = base ∧ (image base).code.length = 4720 := by
  refine ⟨rfl, ?_⟩
  change (image 0#64).code.length = 4720
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
noncomputable def clipped {base : Word} (c : Invocation base) : Invocation base :=
  { c with
    cpu := view (scope base c.cpu) c.cpu
    codeLoaded := code_view c.codeLoaded (fun j fit => by
      rw [(image_extent base).1]
      exact .inl (.inl (caller_region_contains_offset _ c.codeValid j
        (by simpa only [(image_extent base).2] using fit))))
    readLeft := fun _ hit => restrict_byte_read (.inl (.inr (.inr (.inr (.inl hit))))) (c.readLeft _ hit)
    readRight := fun _ hit => restrict_byte_read (.inl (.inr (.inr (.inr (.inr hit))))) (c.readRight _ hit)
    readPool := fun _ hit => restrict_byte_read (.inl (.inr (.inl hit))) (c.readPool _ hit)
    readSquare := fun _ hit => restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (c.readSquare _ hit)
    writeOutput := fun _ hit => restrict_byte_write (.inl hit) (c.writeOutput _ hit)
    readStack := fun _ hit => restrict_byte_read (.inr (.inr hit)) (c.readStack _ hit)
    writeStack := fun _ hit => restrict_byte_write (.inr hit) (c.writeStack _ hit)
    leftLow := by simpa only [view_mem, readWords_view] using c.leftLow
    leftHigh := by simpa only [view_mem, readWords_view] using c.leftHigh
    rightLow := by simpa only [view_mem, readWords_view] using c.rightLow
    rightHigh := by simpa only [view_mem, readWords_view] using c.rightHigh
    modulusValue := by simpa only [view_mem, readWords_view] using c.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using c.inverseValue
    squareValue := by simpa only [view_mem, readWords_view] using c.squareValue }

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem transport {base : Word} (c : Invocation base) {bare serial out : Arm64.State}
    (restored : bare = view (scope base c.cpu) serial)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem out.mem)
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (facts : Result (clipped c) bare) : Result c out := by
  have projected : CPUProjection bare = CPUProjection out := by rw [restored]; exact cpu
  have reg (r : Arm64.Reg) : out.readReg64 r = bare.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projected).symm
  have part (off : Nat) (limit : off + 48 ≤ 96) :
      readWords out.mem ((result c.cpu).base + BitVec.ofNat 64 off) 6 =
        readWords serial.mem ((result c.cpu).base + BitVec.ofNat 64 off) 6 := by
    apply readWords_of_cells ((result c.cpu).base + BitVec.ofNat 64 off) 6 (slice_valid (result c.cpu) off 48 c.resultValid limit (by decide))
    intro p hit
    exact (cells p (.inr (.inl (slice_inside (result c.cpu) off 48 c.resultValid limit (by decide) p hit)))).symm
  have low : readWords out.mem (result c.cpu).base 6 = readWords serial.mem (result c.cpu).base 6 := by
    simpa using part 0 (by decide)
  have answer := facts.answer
  have encodedView (s : Arm64.State) (p : Word) : encoded (view (scope base c.cpu) s).mem p = encoded s.mem p := by
    simp only [encoded, encodeCoefficient, view_mem, readWords_view]
  have viewed : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have output : (result (clipped c).cpu).base = (result c.cpu).base := rfl
  have a : (left (clipped c).cpu).base = (left c.cpu).base := rfl
  have b : (right (clipped c).cpu).base = (right c.cpu).base := rfl
  rw [output, a, b, viewed, encodedView, encodedView, restored] at answer
  simp only [values, view_mem, readWords_view] at answer
  refine ⟨?_, (congrArg Arm64.State.pc projected).symm.trans facts.returns,
    (congrArg Arm64.State.status projected).symm.trans facts.running, (reg _).trans facts.status, ?_, ?_⟩
  · simpa only [values, low, part 48 (by decide)] using answer
  · refine ⟨?_, (congrArg Arm64.State.sp projected).symm.trans facts.abi.stack,
      (congrArg Arm64.State.vregs projected).symm.trans facts.abi.vectors,
      (congrArg Arm64.State.fpsr projected).symm.trans facts.abi.fpsr,
      (congrArg Arm64.State.tpidrEl0 projected).symm.trans facts.abi.threadPointer⟩
    funext i
    exact (reg _).trans (congrFun facts.abi.nonvolatile i)
  · exact fun p held resultAway stackAway => (cells p held).symm.trans
      (frame p (fun h => h.elim resultAway stackAway))

open Crypto.BlsFp2MulNrStandard.ARM64 (FramedCPU FrameScalarFPCR framedStep framedAmbient)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (scalarOfFetch)

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {op : Arm64.Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (image base).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (image base).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : FrameScalarFPCR hardware) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (scalarOfFetch (scalar_fetches base) site) effect).trans
      (ambientFrames tick s))

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : Crypto.ARM64.Linked.LinkedSchedule (oneImage base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

def Executed {base : Word} (c : Invocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  LinkedSchedule (oneImage base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, LinkedExecution (oneImage base) c.cpu events serial ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)

set_option maxRecDepth 18000 in
private theorem checked_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ events out, Replay (image base) (clipped c).cpu code events (runDecoded code (clipped c).cpu) ∧
      Executed c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  have facts := full_serial (clipped c)
  obtain ⟨events, walk⟩ := path_of_running (clipped c).pc (clipped c).codeLoaded facts.running
  have execution := linked walk allowedCode
  have start : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have access := execution.borrowed_accesses (by rw [start]; exact view_scoped _ _)
  obtain ⟨serial, actual, restored, frame⟩ := restore_linked_path execution c.cpu start
  obtain ⟨out, scheduled, cpu, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨events, out, walk, ⟨scheduled, scheduledFPCR scheduled, serial, actual, frame⟩,
    transport c restored cpu cells frame facts, access⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 1180
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic a b := PublicRegisters publicEntry a.cpu b.cpu

namespace bls_fp2_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨events, out, walk, scheduled, result, allowed⟩ := checked_call c env
    exact ⟨out, events, scheduled, by change events.length ≤ 1180; exact (walk.event_count.trans exact_code.2).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨events, outA, walkA, scheduleA, _, _⟩ := checked_call a envA
    obtain ⟨other, outB, walkB, scheduleB, _, _⟩ := checked_call b envB
    have sameRegisters : PublicRegisters publicEntry (clipped a).cpu (clipped b).cpu := by
      change PublicRegisters publicEntry a.cpu b.cpu at same
      exact ⟨same.pc, same.stack, fun r h => by simpa only [clipped, view_reg] using same.values r h⟩
    rw [← public_trace walkA walkB sameRegisters] at scheduleB
    exact ⟨outA, outB, events, events.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp2_mul
end Crypto.BlsFp2MulStandard.ARM64
