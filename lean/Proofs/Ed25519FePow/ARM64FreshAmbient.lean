import Proofs.Ed25519FePow.ARM64FreshABI
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation LinkedExecution LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_sp view_reg view_scoped code_view
  restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.X25519.Add.ARM64 (readWords)

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : Operation op) (protectedRegion : Word → Prop)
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

theorem schedule_owned {imageAt : Image → Arm64.Program} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : LinkedExecution imageAt s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ ev ∈ obs, CallAccess scope (observedAccessEvent ev)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule imageAt env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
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
    have tailOwned : ∀ event ∈ obs, CallAccess scope (observedAccessEvent event) := by
      intro event present
      exact owned event (List.mem_cons_of_mem _ present)
    obtain ⟨result, later, regs, memory⟩ := ih tailOwned (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

private theorem view_field (sc : BorrowScope) (s : State) (p : Word) :
    fieldAt (view sc s) p = fieldAt s p := by
  simp only [fieldAt, readWords, view_mem, restricted_read64]

set_option maxRecDepth 18000 in
private theorem view_wrapper_code {base : Word} (c : Call base) :
    (powerProgram base).CodeLoaded (view (borrow base c.cpu) c.cpu).mem := by
  apply code_view c.wrapper
  intro i bound
  apply Or.inl
  apply Or.inl
  exact caller_region_contains_offset _ c.wrapperValid i bound

set_option maxRecDepth 18000 in
private theorem view_child_code {base : Word} (c : Call base) :
    (Crypto.Ed25519.FeMul.ARM64.image (productArea base).base).CodeLoaded (view (borrow base c.cpu) c.cpu).mem := by
  apply code_view c.multiplier
  intro i bound
  apply Or.inl
  apply Or.inr
  apply Or.inl
  exact caller_region_contains_offset _ c.productValid i bound

noncomputable def Call.restrict {base : Word} (c : Call base) : Call base where
  cpu := view (borrow base c.cpu) c.cpu
  entry := c.entry
  running := c.running
  wrapper := view_wrapper_code c
  multiplier := view_child_code c
  wrapperValid := c.wrapperValid
  productValid := c.productValid
  inputValid := c.inputValid
  exponentValid := c.exponentValid
  outputValid := c.outputValid
  inputAligned := c.inputAligned
  exponentAligned := c.exponentAligned
  outputAligned := c.outputAligned
  stackAligned := c.stackAligned
  stackFits := c.stackFits
  returnAligned := c.returnAligned
  exponentFits := by
    rw [show (exponentArea (view (borrow base c.cpu) c.cpu)).base = (exponentArea c.cpu).base from rfl, view_field]
    exact c.exponentFits
  stackWrapper := c.stackWrapper
  stackMultiplier := c.stackMultiplier
  stackInput := c.stackInput
  stackExponent := c.stackExponent
  stackOutput := c.stackOutput
  outputWrapper := c.outputWrapper
  outputMultiplier := c.outputMultiplier
  outputInput := c.outputInput
  outputExponent := c.outputExponent
  inputRead := fun p inside => restrict_byte_read (.inl (.inr (.inr (.inl inside)))) (c.inputRead p inside)
  exponentRead := fun p inside => restrict_byte_read (.inl (.inr (.inr (.inr inside)))) (c.exponentRead p inside)
  outputWrite := fun p inside => restrict_byte_write (.inr inside) (c.outputWrite p inside)
  stackRead := fun p inside => restrict_byte_read (.inr (.inl inside)) (c.stackRead p inside)
  stackWrite := fun p inside => restrict_byte_write (.inl inside) (c.stackWrite p inside)

def Call.Environment {base : Word} (c : Call base) := BorrowEnvironment (borrow base c.cpu) (fun _ => True)

structure ScheduledResult {base : Word} (c : Call base) (out : State) : Prop where
  exact : fieldAt out (outputArea c.cpu).base = foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu)
  residue : RepresentsPower (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu)
    (fieldAt out (outputArea c.cpu).base)
  returns : out.pc = c.cpu.readReg64 .lr
  active : out.status = .Running
  success : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(stackArea c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem projection_view (sc : BorrowScope) (s : State) : CPUProjection (view sc s) = CPUProjection s := by
  cases s
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem realize_value {base : Word} (c : Call base) (env : c.Environment)
    {endSmall : State} {seen : List InstructionObservation}
    (result : SerialResult c.restrict endSmall)
    (trace : LinkedExecution (imageAt base) c.restrict.cpu seen endSmall) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ ScheduledResult c out ∧
      ∀ event ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent event) := by
  let small := c.restrict
  have owned := trace.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨serial, native, viewResult, unmodified⟩ := restore_linked_path trace c.cpu rfl
  obtain ⟨out, run, cpu, memory⟩ := schedule_owned native env owned 0 c.cpu rfl (fun _ _ => rfl)
  have serialRelated : CPUProjection endSmall = CPUProjection serial := by
    rw [viewResult, projection_view]
  have outRelated := serialRelated.trans cpu
  have model := modeled_abi_of_projection c.cpu small.cpu endSmall out (projection_view _ _) outRelated
    (serial_abi small trace result)
  have output : fieldAt out (outputArea c.cpu).base = fieldAt endSmall (outputArea c.cpu).base := by
    rw [viewResult, view_field]
    apply field_eq_of_cells
    intro i
    exact (memory _ (.inr (.inr (caller_region_contains_offset _ c.outputValid i.val i.isLt)))).symm
  have folded : fieldAt out (outputArea c.cpu).base =
      foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu) := by
    rw [output]
    have exactResult := result.exact
    change fieldAt endSmall (outputArea c.cpu).base =
      foldedReference (fieldAt (view _ c.cpu) (inputArea c.cpu).base)
        (fieldAt (view _ c.cpu) (exponentArea c.cpu).base) at exactResult
    simpa only [view_field] using exactResult
  refine ⟨out, run, ?_, owned⟩
  refine {
    exact := folded
    residue := ?_
    returns := (congrArg State.pc outRelated).symm.trans result.pc
    active := (congrArg State.status outRelated).symm.trans result.running
    success := ?_
    abi := model
    frame := ?_
  }
  · rw [folded]
    exact foldedReference_rfc _ _ c.exponentFits
  · rw [← projection_read64 out, ← outRelated, projection_read64]
    exact result.success
  · intro p held outsideStack outsideOutput
    exact (memory p held).symm.trans (unmodified p (fun h => h.elim outsideStack outsideOutput))

theorem ambient_result {base : Word} (c : Call base) (env : c.Environment) :
    ∃ out seen, LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧
      seen.length ≤ instructionBound ∧ ScheduledResult c out ∧
      ∀ event ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent event) := by
  have result := serial_result c.restrict
  obtain ⟨seen, trace, bound⟩ := result.bounded
  obtain ⟨out, run, value, accesses⟩ := realize_value c env result trace
  exact ⟨out, seen, run, bound, value, accesses⟩

end Crypto.Ed25519.FePow.ARM64
