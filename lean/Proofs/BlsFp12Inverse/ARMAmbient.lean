import Proofs.BlsFp12Inverse.ARMFPCR
import Proofs.BlsFp12Inverse.ARMEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace Crypto.BlsFp12Inverse.ARM64.Ambient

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
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (element values fp6_bytes_agree)
open Arm64 (State)
open Crypto.Baseline (Address)

def Environment {base : Word} (c : Invocation base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬((layout c.cpu).region .result).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem product_size (a : Word) :
    (Crypto.BlsFp2MulStandard.ARM64.image a).code.length = 4720 := by
  have frozen : (Crypto.BlsFp2MulStandard.ARM64.image a).code =
      (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code := by
    unfold Crypto.BlsFp2MulStandard.ARM64.image
    simp only [Crypto.HMACSHA256.ARM64.programAt]
  rw [frozen]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem inverseExtent (base : Word) (i : BlsFp6Inverse.ARM64.Image) :
    (BlsFp6Inverse.ARM64.imageAt base i).base = (BlsFp6Inverse.ARM64.codeArea base i).base ∧
    (BlsFp6Inverse.ARM64.imageAt base i).code.length ≤ (BlsFp6Inverse.ARM64.codeArea base i).bytes := by
  cases i with
  | multiply =>
    refine ⟨rfl, ?_⟩
    simp only [BlsFp6Inverse.ARM64.imageAt, BlsFp6Inverse.ARM64.codeArea, Crypto.BlsFp2MulStandard.ARM64.codeRegion, product_size, le_refl]
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | add j | subtract j | nonresidue j | square j =>
    cases j <;> exact ⟨rfl, le_of_eq rfl⟩
  | inverse j =>
    cases j with
    | multiply => exact ⟨(Crypto.BlsFp2Inverse.ARM64.nested_product_address (BlsFp6Inverse.ARM64.inverseBase base)).symm, le_of_eq rfl⟩
    | _ => exact ⟨rfl, le_of_eq rfl⟩


set_option maxHeartbeats 6000000 in
private theorem mulExtent (base : Word) (i : BlsFp6MulStandard.ARM64.Image) :
    (BlsFp6MulStandard.ARM64.imageAt base i).base = (BlsFp6MulStandard.ARM64.codeArea base i).base ∧
    (BlsFp6MulStandard.ARM64.imageAt base i).code.length ≤ (BlsFp6MulStandard.ARM64.codeArea base i).bytes := by
  cases i with
  | multiply =>
    refine ⟨rfl, ?_⟩
    simp only [BlsFp6MulStandard.ARM64.imageAt, BlsFp6MulStandard.ARM64.codeArea, Crypto.BlsFp2MulStandard.ARM64.codeRegion, product_size, le_refl]
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | add j | subtract j | nonresidue j =>
    cases j <;> exact ⟨rfl, le_of_eq rfl⟩

set_option maxHeartbeats 6000000 in
private theorem extent (base : Word) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
    (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | multiply j => exact mulExtent (multiplyBase base) j
  | inverse j => exact inverseExtent (inverseBase base) j
  | wrapper | negate => exact ⟨rfl, le_of_eq rfl⟩
  | subtract j => cases j with
    | wrapper => exact ⟨rfl, le_of_eq rfl⟩
    | child i => cases i <;> exact ⟨rfl, le_of_eq rfl⟩
  | rotate j => cases j with
    | wrapper => exact ⟨rfl, le_of_eq rfl⟩
    | fp2 i => cases i <;> exact ⟨rfl, le_of_eq rfl⟩

theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
    (imageAt base i).code.length ≤ (codeArea base i).bytes :=
  extent base i

private theorem scope_view (base : Word) (sc : BorrowScope) (s : Arm64.State) :
    scope base (view sc s) = scope base s := rfl

private theorem input_view (sc : BorrowScope) (s : Arm64.State) : inputValue (view sc s) = inputValue s := by
  simp only [inputValue, element, Layout.base, layout, readFp6, readFp2, readWords, view_mem, view_reg, view_sp, restricted_read64]

private theorem output_view (sc : BorrowScope) (s t : Arm64.State) :
    outputValue (view sc s) (view sc t) = outputValue s t := by
  simp only [outputValue, values, Layout.base, layout, readFp6, readFp2, readWords, view_mem, view_reg, view_sp, restricted_read64]

private noncomputable def clipped {base : Word} (c : Invocation base) : ClosedInvocation base := by
  let sc := scope base c.cpu
  refine { c with
    cpu := view sc c.cpu, loaded := ?_,
    readInput := ?_, writeOutput := ?_, readOutput := ?_,
    readStack := ?_, writeStack := ?_, readConstants := ?_,
    canonical := ?_, constantValues := ?_,
    permissions := Crypto.BlsFp12Mul.ARM64.view_scoped sc c.cpu.mem }
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(extent base i).1]
    exact caller_region_contains_offset _ (c.validCode i) j (Nat.lt_of_lt_of_le hj (extent base i).2)
  · exact fun p hit => restrict_byte_read (.inl (.inr (.inr hit))) (c.readInput p hit)
  · exact fun p hit => restrict_byte_read (.inr (.inl hit)) (c.readOutput p hit)
  · exact fun p hit => restrict_byte_write (.inl hit) (c.writeOutput p hit)
  · exact fun p hit => restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
  · exact fun p hit => restrict_byte_write (.inr hit) (c.writeStack p hit)
  · exact fun p hit => restrict_byte_read (.inl (.inr (.inl hit))) (c.readConstants p hit)
  · intro i
    change (coefficients (layout c.cpu) (view sc c.cpu).mem .input i).canonical
    simpa only [coefficients, readFp6, readFp2, readWords, view_mem, restricted_read64] using c.canonical i
  · have h := c.constantValues
    constructor
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseExponent
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseOne
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseModulus
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseWord
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseSquare
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.moduli
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.squareWord
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseProductWord
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.modulusValue
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.inverseValue
    · simpa only [readWords, Crypto.BlsFp2Mul.ARM64.readWords, view_mem, restricted_read64] using h.squareValue

private theorem projected_output {base : Address} (c : Invocation base) {s t : State}
    (agrees : SameCellsOn (scope base c.cpu).protected s.mem t.mem) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have part (i : Fin 2) : coefficients (layout c.cpu) s.mem .result i =
      coefficients (layout c.cpu) t.mem .result i := by
    unfold coefficients
    apply fp6_bytes_agree _ _ (field_valid (valid_layout c) .result i)
    intro p hit
    exact agrees p (.inr (.inl (field_inside (valid_layout c) .result i p hit)))
  have low := part 0
  have high := part 1
  unfold coefficients Layout.address at low high
  rw [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at low
  change Crypto.BlsFp6Neg.readFp6 s.mem (((layout c.cpu).base .result) + 288#64) =
    Crypto.BlsFp6Neg.readFp6 t.mem (((layout c.cpu).base .result) + 288#64) at high
  unfold outputValue values
  rw [low, high]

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

def Scheduled {base : Word} (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem realize {base : Word} (c : Invocation base) (env : Environment c)
    {s : Arm64.State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) (clipped c).cpu events s)
    (result : SerialResult (clipped c).toInvocation s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let sc := scope base c.cpu
  have rights : ∀ e ∈ events, CallAccess sc (observedAccessEvent e) :=
    walk.borrowed_accesses (clipped c).permissions
  obtain ⟨serial, path, endpoint, frame⟩ :=
    restore_linked_path walk c.cpu (show (clipped c).cpu = view sc c.cpu from rfl)
  obtain ⟨out, run, cpu, cells⟩ := schedule_owned path env rights 0 c.cpu rfl (fun _ _ => rfl)
  have value := result.value
  change outputValue (view sc c.cpu) s = reference (inputValue (view sc c.cpu)) at value
  rw [endpoint, output_view, input_view] at value
  have project : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (clipped c).cpu s out rfl project result.abi
  refine ⟨out, ⟨run, scheduledFPCR run, serial, path, frame⟩,
    ⟨(projected_output c cells).symm.trans value, ?_, ?_, abi, ?_, ?_⟩, rights⟩
  · have same : s.readReg64 .x0 = out.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (q : Arm64.State) => q.readReg64 .x0) project
    exact same.symm.trans result.status
  · exact (congrArg Arm64.State.pc project).symm.trans result.returns
  · exact (congrArg Arm64.State.status project).symm.trans result.live
  · intro p held awayStack awayOut
    exact (cells p held).symm.trans (frame p (fun h => h.elim awayOut awayStack))

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => Scheduled c env events out
  costed := fun {base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_fp12_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, walk, _, result, _⟩ :=
      paired (clipped c).toInvocation (clipped c).toInvocation ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, history, outcome, touches⟩ := realize c env walk result
    exact ⟨out, events, history, limit, outcome,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ touches event seen⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, left, right, resultC, resultD⟩ :=
      paired (clipped c).toInvocation (clipped d).toInvocation
        ⟨same.sp, same.input, same.output, same.lr⟩
    obtain ⟨outC, historyC, _, _⟩ := realize c envC left resultC
    obtain ⟨outD, historyD, _, _⟩ := realize d envD right resultD
    exact ⟨outC, outD, events, events.length, ⟨historyC, rfl⟩, ⟨historyD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp12_inverse

end Crypto.BlsFp12Inverse.ARM64.Ambient
