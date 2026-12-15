import Proofs.BlsG1AddAffine.ARMFPCR
import Proofs.BlsG1AddAffine.ARMEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsG1Mul.ARMStandardDoubleView
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1AddAffine.ARM64.Ambient

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG1Mul.ARM64.Standard (double_readPoint_view double_pointValue_view)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)

def firstPoint (s : Arm64.State) := BlsG1Double.readPoint s.mem (layout s).first
def secondPoint (s : Arm64.State) := readAffine s.mem (layout s).second

/-- Native caller state with the required buffers, linked code and ABI resources. -/
structure Call (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : ImagesLoaded base cpu
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : ∀ op, (constantPool base op).Valid
  oneValid : (onePool base).Valid
  stackValid : (stackRegion cpu).Valid
  sourceValid : ∀ second, (inputRegion (layout cpu) second).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (inputRegion (layout cpu) second)
  stackSource : ∀ second, (stackRegion cpu).Disjoint (inputRegion (layout cpu) second)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (constantPool base op)
  stackOne : (stackRegion cpu).Disjoint (onePool base)
  stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (constantPool base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (onePool base)
  outCode : ∀ image, (pointRegion (layout cpu).destination).Disjoint (imageRegion base image)
  readSource : ∀ second p, (inputRegion (layout cpu) second).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ op p, (constantPool base op).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ second i, inputValue (layout cpu) cpu.mem second i < modulus
  modulusMatches : ∀ op, readWords cpu.mem (constantPool base op).base = modulusWords
  oneMatches : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  inverseMatches : cpu.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  alignedCode : base.toNat % 4 = 0
  curveFirst : onCurve (decode (firstPoint cpu))
  curveSecond : onCurve (decodeAffine (secondPoint cpu))

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem code_extent (base : Word) (image : Image) :
    (image.program base).code.length ≤ (imageRegion base image).bytes := by
  have length : (image.program base).code = (image.program 0#64).code := by
    cases image <;> simp only [Image.program, program, Crypto.Poly1305.ARM64.routineImage,
      BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program,
      BlsFpMul.ARM64.StandardPublic.program, HMACSHA256.ARM64.programAt]
  have bytes : (imageRegion base image).bytes = (imageRegion 0#64 image).bytes := by
    cases image <;> simp only [imageRegion, BlsFpAdd.ARM64.Standard.imageRegion,
      BlsFpSub.ARM64.Standard.imageRegion, BlsFpMul.ARM64.StandardCall.imageRegion]
  rw [length, bytes]
  cases image <;> decide +kernel

private theorem add_scope_view (base : BitVec 64) (sc : BorrowScope) (s : Arm64.State) :
    scopeAt base (view sc s) = scopeAt base s := by
  simp [scopeAt, layout,
    stackRegion, source]

private theorem add_view_permissions (base : BitVec 64) (s : Arm64.State) :
    Crypto.HMACSHA256.ARM64.ScopedPermissions
      (scopeAt base (view (scopeAt base s) s))
      (view (scopeAt base s) s).mem := by
  rw [add_scope_view, Crypto.BlsFp12Mul.ARM64.view_mem]
  exact Crypto.BlsFp12Mul.ARM64.view_scoped _ _

private noncomputable def clipped {base : Word} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu, pc := c.pc, live := c.live, code := ?_,
    codeValid := c.codeValid, poolValid := c.poolValid, stackValid := c.stackValid, oneValid := c.oneValid,
    sourceValid := c.sourceValid, outputValid := c.outputValid, aliases := .inr (c.disjoint false), outputAffine := c.disjoint true,
    stackSource := c.stackSource, stackOutput := c.stackOutput, stackPool := c.stackPool, stackOne := c.stackOne, outOne := c.outOne,
    stackCode := c.stackCode, outPool := c.outPool, outCode := c.outCode, readSource := ?_,
    readPool := ?_, readOne := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_, aligned := c.aligned,
    alignedReturn := c.alignedReturn, alignedSource := c.alignedSource, alignedOutput := c.alignedOutput,
    canonical := ?_, modulusMatches := ?_, oneMatches := ?_, inverseMatches := ?_, permissions := add_view_permissions base c.cpu }
  · intro image
    apply code_view (c.code image)
    intro i hi
    refine .inl (.inl ⟨image, ?_⟩)
    have address : (image.program base).base = (imageRegion base image).base := by cases image <;> rfl
    rw [address]
    exact caller_region_contains_offset _ (c.codeValid image) i (lt_of_lt_of_le hi (code_extent base image))
  · intro side p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr ⟨⟨side,hit⟩, fun h => c.disjoint side p ⟨h,hit⟩⟩)))) (c.readSource side p hit)
  · intro op p hit
    exact restrict_byte_read (.inl (.inr (.inl ⟨op,hit⟩))) (c.readPool op p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (c.readOne p hit)
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (c.writeStack p hit)
  · intro p hit
    exact restrict_byte_write (.inl hit) (c.writeOutput p hit)
  · intro side i
    simpa only [inputValue, Crypto.BlsFp2Mul.fieldValue, readWords, view_mem, restricted_read64] using c.canonical side i
  · intro op
    simpa only [readWords, view_mem, restricted_read64] using c.modulusMatches op
  · simpa only [readWords, view_mem, restricted_read64] using c.oneMatches
  · simpa only [view_mem, restricted_read64] using c.inverseMatches

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op) (protectedRegion : Word → Prop)
    (s t : Arm64.State) (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn protectedRegion s.mem t.mem)
    (accesses : ProtectedAccesses protectedRegion op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn protectedRegion (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases admitted with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed s t cpu memory accesses live
  | call d =>
    refine ⟨?_, memory, rfl⟩
    rw [call_projection, call_projection, cpu]
  | pure effects =>
    refine ⟨?_, ?_, effects.keepsPlatform t⟩
    · rw [effects.projects, effects.projects, cpu]
    · rwa [effects.keepsMemory, effects.keepsMemory]

private theorem schedule_owned {imageAt : Image → Arm64.Program} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution imageAt s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (rights : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, Crypto.ARM64.Linked.LinkedSchedule imageAt env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := rights _ (List.mem_cons_self ..)
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (imageAt routine).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (fun e he => rights e (List.mem_cons_of_mem _ he)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
/-- Interleaved native execution and its serial witness on the same complete caller state. -/

def Scheduled {base : Word} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)

private theorem output_agrees {base : Word} (c : Call base) {a b : Arm64.Memory}
    (holds : SameCellsOn (scopeAt base c.cpu).protected a b) :
    pointValue a (layout c.cpu).destination = pointValue b (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue a (p+BitVec.ofNat 64 (48 * Fin.val i)) =
      Crypto.BlsFp2Mul.fieldValue b (p+BitVec.ofNat 64 (48 * Fin.val i)) := by
    let region := slice (pointRegion p) (48 * Fin.val i) 48
    have fit : 48 * Fin.val i+48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have word := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ word
    intro addr hit
    exact holds addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) addr hit)))
  have one := read 0
  change Crypto.BlsFp2Mul.fieldValue a (p+0#64) = Crypto.BlsFp2Mul.fieldValue b (p+0#64) at one
  rw [BitVec.add_zero] at one
  exact Prod.ext one (Prod.ext (read 1) (read 2))

private theorem checked {base : Word} (c : Call base) (env : c.Environment) :
    ∃ smallOut out events, Transcript (clipped c) smallOut events ∧
      Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  let small := clipped c
  obtain ⟨smallOut,events,path,transcript,result⟩ := serial small
  have rights : ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
    simpa only [show scopeAt base small.cpu = scopeAt base c.cpu from add_scope_view _ _ _] using
      path.borrowed_accesses small.permissions
  obtain ⟨serialOut,serialPath,endpoint,frame⟩ :=
    restore_linked_path path c.cpu (show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl)
  obtain ⟨out,run,cpu,cells⟩ := schedule_owned serialPath env rights 0 c.cpu rfl (fun _ _ => rfl)
  have fullValue := result.value
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at fullValue
  have value : pointValue serialOut.mem (layout c.cpu).destination =
      reference (firstPoint c.cpu) (secondPoint c.cpu) := by
    simpa only [layout, firstPoint, secondPoint, view_mem, view_reg, view_sp,
      double_readPoint_view, double_pointValue_view, readAffine, readWords, restricted_read64] using fullValue
  have caller := result.caller
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at caller
  have status := result.status
  rw [endpoint] at status
  have platform := family_platform path
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at platform
  have reg (r : Arm64.Reg) : out.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  refine ⟨smallOut,out,events,transcript,⟨run,scheduledFPCR run,serialOut,serialPath,frame⟩,⟨?_,?_,?_,?_,?_⟩,rights⟩
  · exact (output_agrees c cells).symm.trans value
  · exact ⟨(congrArg Arm64.State.pc cpu).symm.trans caller.returns,
      (congrArg Arm64.State.sp cpu).symm.trans caller.stack,
      (congrArg Arm64.State.status cpu).symm.trans caller.live,
      fun i => (reg _).trans (caller.saved i)⟩
  · exact (reg .x0).trans status
  · exact ⟨(reg .x18).trans (platform.regs 18 (by decide)),
      (congrArg Arm64.State.vregs cpu).symm.trans platform.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩
  · exact fun p held away => (cells p held).symm.trans (frame p away)

/-- The serial path of the checked ambient call, including the full frame
    needed to compose it with a caller that keeps data in its own stack. -/
structure NativeRun {base : Word} (c : Call base) (events : List InstructionObservation) (out : Arm64.State) : Prop where
  path : LinkedExecution base c.cpu events out
  result : Result c out
  frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem native_run {base : Word} (c : Call base) :
    ∃ out events,  (∃ smallOut, Transcript (clipped c) smallOut events) ∧ NativeRun c events out := by
  let small := clipped c
  obtain ⟨smallOut,events,path,transcript,result⟩ := serial small
  obtain ⟨serialOut,serialPath,endpoint,frame⟩ :=
    restore_linked_path path c.cpu (show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl)
  have fullValue := result.value
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at fullValue
  have value : pointValue serialOut.mem (layout c.cpu).destination =
      reference (firstPoint c.cpu) (secondPoint c.cpu) := by
    simpa only [layout, firstPoint, secondPoint, view_mem, view_reg, view_sp,
      double_readPoint_view, double_pointValue_view, readAffine, readWords, restricted_read64] using fullValue
  have caller := result.caller
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at caller
  have status := result.status
  rw [endpoint] at status
  have platform := family_platform path
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at platform
  refine ⟨serialOut,events,⟨smallOut,transcript⟩,serialPath,⟨value,?_,status,?_,fun p _ h => frame p h⟩,frame⟩
  · exact ⟨caller.returns,caller.stack,caller.live,fun i => caller.saved i⟩
  · exact ⟨platform.regs 18 (by decide),platform.vectors,platform.fpsr,platform.threadPointer⟩

theorem paired_native {base : Word} (a b : Call base) (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, NativeRun a events u ∧ NativeRun b events v ∧
      events.length ≤ stepsBound := by
  obtain ⟨u,e,⟨_,traceA⟩,runA⟩ := native_run a
  obtain ⟨v,f,⟨_,traceB⟩,runB⟩ := native_run b
  have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
    by
      refine ⟨same.layoutEq, same.stack, same.link, ?_, ?_⟩
      · simpa only [clipped, layout, view_sp, view_reg, view_mem, double_readPoint_view] using same.first
      · simpa only [clipped, layout, view_sp, view_reg, view_mem, readAffine, readWords, restricted_read64] using same.second
  rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
  exact ⟨u,v,e,runA,runB,transcript_count traceA⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_,out,events,trace,run,result,rights⟩ := checked c env
    exact ⟨out,events,run,(transcript_count trace),result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,outA,e,traceA,runA,_,_⟩ := checked a envA
    obtain ⟨_,outB,f,traceB,runB,_,_⟩ := checked b envB
    change SamePublic a.cpu b.cpu at same
    have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
      by
        refine ⟨same.layoutEq, same.stack, same.link, ?_, ?_⟩
        · simpa only [clipped, layout, view_sp, view_reg, view_mem, double_readPoint_view] using same.first
        · simpa only [clipped, layout, view_sp, view_reg, view_mem, readAffine, readWords, restricted_read64] using same.second
    rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
    exact ⟨outA,outB,e,_,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_affine
end Crypto.BlsG1AddAffine.ARM64.Ambient
