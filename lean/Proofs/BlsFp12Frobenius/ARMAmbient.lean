import Proofs.BlsFp12Frobenius.ARMFPCR
import Proofs.BlsFp12Frobenius.ARMEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace Crypto.BlsFp12Frobenius.ARM64.Ambient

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

open Crypto.BlsFp6Neg (readFp2 readFp6)

open Crypto.BlsFp12Mul (element values)
open Crypto.BlsFp12Mul.ARM64 (readFp6_view readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 view_read_coefficients)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

structure Call (base : Word) extends Resources base where
  alignedCode : base.toNat % 4 = 0

def Environment {base : Word} (c : Call base) := BorrowEnvironment (parameters base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : Arm64.State) : Prop where
  value : values out.mem (output c.cpu) = reference (element c.cpu.mem (input c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  zero : out.readReg64 .x0 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬(parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem product_size (a : Word) :
    (Crypto.BlsFp2MulStandard.ARM64.image a).code.length = 4720 := by
  have frozen : (Crypto.BlsFp2MulStandard.ARM64.image a).code =
      (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code := by
    unfold Crypto.BlsFp2MulStandard.ARM64.image
    simp only [Crypto.HMACSHA256.ARM64.programAt]
  rw [frozen]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem extent (base : Word) (i : Image) :
    (imageAt base i).base = (i.region base).base ∧
    (imageAt base i).code.length ≤ (i.region base).bytes := by
  cases i with
  | multiply =>
    refine ⟨rfl, ?_⟩
    simp only [imageAt, Image.program, Image.region, Crypto.BlsFp2MulStandard.ARM64.codeRegion, product_size, le_refl]
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | negate => exact ⟨rfl, le_of_eq rfl⟩

theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (i.region base).base ∧
    (imageAt base i).code.length ≤ (i.region base).bytes :=
  extent base i

private noncomputable def clipped {base : Word} (c : Call base) : Invocation base := by
  let sc := parameters base c.cpu
  refine { c.toResources with
    cpu := view sc c.cpu, placed := ?_, permissionScope := Crypto.BlsFp12Mul.ARM64.view_scoped sc c.cpu.mem,
    canonical := ?_, tableWords := ?_, offsets := ?_, degrees := ?_,
    negValue := ?_, modulusValue := ?_, inverseValue := ?_, squareValue := ?_,
    readTable := ?_, readInput := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_ }
  · intro i
    apply code_view (c.placed i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    change (i.region base).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
    rw [(extent base i).1]
    exact caller_region_contains_offset _ (c.codeValid i) j (Nat.lt_of_lt_of_le hj (extent base i).2)
  · intro i
    rw [view_mem, view_read_coefficients]
    exact c.canonical i
  · intro i
    rw [view_mem, view_read_coefficients]
    exact c.tableWords i
  · intro i
    simpa only [view_mem, Arm64.Memory.read16, restricted_read8] using c.offsets i
  · intro i
    simpa only [view_mem, Arm64.Memory.read16, restricted_read8] using c.degrees i
  · rw [view_mem, readWords_view]; exact c.negValue
  · rw [view_mem, readWords_view]; exact c.modulusValue
  · rw [view_mem, restricted_read64]; exact c.inverseValue
  · rw [view_mem, readWords_view]; exact c.squareValue
  · exact fun t p hit => restrict_byte_read (.inl (.inr (.inl ⟨t, hit⟩))) (c.readTable t p hit)
  · exact fun p hit => restrict_byte_read (.inl (.inr (.inr ⟨hit, fun o => c.placement p ⟨o, hit⟩⟩))) (c.readInput p hit)
  · exact fun p hit => restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
  · exact fun p hit => restrict_byte_write (.inr hit) (c.writeStack p hit)
  · exact fun p hit => restrict_byte_write (.inl hit) (c.writeOutput p hit)

/-- A parent can run this child under the permissions of its own declared regions. -/
theorem scoped_entry {base : Word} (c : Call base) :
    ∃ d : Invocation base, d.cpu = view (parameters base c.cpu) c.cpu :=
  ⟨clipped c, rfl⟩

private theorem generic {base : Word} {s t : Arm64.State} {e}
    (path : ARM64.LinkedExecution base s e t) : Crypto.ARM64.Linked.LinkedExecution (imageAt base) s e t := by
  induction path with
  | nil s live => exact .nil s live
  | @step s out op routine events allowed running site fetched _ _ ih =>
    have ok : Crypto.ARM64.Linked.Operation op := by
      cases allowed with
      | localStep valid => exact .localStep valid
      | call d => exact .call d
    exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := imageAt base) (routine := routine) ok running site fetched ih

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

def Scheduled {base : Word} (c : Call base) (env : Environment c)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(parameters base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem realize {base : Word} (c : Call base) (env : Environment c) :
    ∃ out events, Scheduled c env events out ∧ Result c out ∧ events.length = stepsBound ∧
      Transcript base (clipped c).cpu events ∧
      ∀ event ∈ events, CallAccess (parameters base c.cpu) (observedAccessEvent event) := by
  let sc := parameters base c.cpu
  obtain ⟨s, events, walk, bare, count, trace⟩ := linked_return (clipped c) c.alignedCode
  have result := transport_result (clipped c) rfl (fun _ _ => rfl) bare walk.platform_frame
  have rights := walk.borrowed_accesses (clipped c).permissionScope
  obtain ⟨serial, path, endpoint, frame⟩ :=
    restore_linked_path (generic walk) c.cpu (show (clipped c).cpu = view sc c.cpu from rfl)
  obtain ⟨out, run, cpu, cells⟩ := schedule_owned path env rights 0 c.cpu rfl (fun _ _ => rfl)
  have value := result.value
  change values s.mem (output c.cpu) = reference (element (view sc c.cpu).mem (input c.cpu)) at value
  rw [endpoint, values, element, view_mem, view_mem, readFp6_view, readFp6_view, readFp6_view, readFp6_view] at value
  have sameValues : values serial.mem (output c.cpu) = values out.mem (output c.cpu) := by
    apply valueLane_injective
    intro i
    rw [lane_value, lane_value]
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (lane_valid c.outputValid i)
    intro p held
    exact cells p (.inr (.inl (lane_inside c.outputValid i p held)))
  have project : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (clipped c).cpu s out rfl project result.abi
  refine ⟨out, events, ⟨run, scheduledFPCR run, serial, path, frame⟩,
    ⟨sameValues.symm.trans value, (congrArg Arm64.State.pc project).symm.trans result.returns, abi,
      (congrArg Arm64.State.status project).symm.trans result.live, ?_, ?_⟩, count, trace, rights⟩
  · have same : s.readReg64 .x0 = out.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (q : Arm64.State) => q.readReg64 .x0) project
    exact same.symm.trans result.zero
  · intro p held away
    exact (cells p held).symm.trans (frame p away)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => Scheduled c env events out
  costed := fun {base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_fp12_frobenius

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, schedule, result, bound, _, access⟩ := realize c env
    exact ⟨out, events, schedule, bound.le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, _, traceA, _⟩ := realize a envA
    obtain ⟨outB, f, scheduleB, _, _, traceB, _⟩ := realize b envB
    have same' : SamePublic (clipped a).cpu (clipped b).cpu := ⟨same.sp, same.input, same.output, same.link⟩
    rw [← transcript_public (clipped a) (clipped b) same' traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal
end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.ARM64.Ambient
