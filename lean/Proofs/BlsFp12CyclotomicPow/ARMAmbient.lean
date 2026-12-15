import Proofs.BlsFp12CyclotomicPow.ARMFPCR
import Proofs.BlsFp12CyclotomicPow.ARMEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64.Ambient

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

open Crypto.BlsFp6Neg (readFp2 readFp6)

open Crypto.BlsFp12Mul (element values)
open Crypto.BlsFp12Mul.ARM64 (readFp6_view readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 view_read_coefficients)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

open Crypto.BlsFp12Mul (isCanonical toFp12)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp6Mul.RISCV64 (default_view_read_words)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Call (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  alignedImage : base.toNat % 8 = 0
  live : cpu.status = .Running
  placed : ∀ i, (Image.program base i).CodeLoaded cpu.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  constantsValid : ∀ i, (constantRegion base i).Valid
  stackValid : (stack cpu).Valid
  stackAvailable : 3664 ≤ cpu.sp.toNat
  baseValid : (baseRegion cpu).Valid
  resultValid : (resultRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion base i)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (imageRegion base i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion base i)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  baseCanonical : isCanonical cpu.mem (baseRegion cpu).base
  subgroup : ValidBase (toFp12 (element cpu.mem (baseRegion cpu).base))
  scalarAligned : ∀ i, (constantRegion base (.scalar i)).base.toNat % 8 = 0
  productAligned : ∀ i, (constantRegion base (.product i)).base.toNat % 8 = 0
  scalarMatch : ∀ i, BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base (.scalar i)).base = BlsFpNeg.modulusWords
  productMatch : ∀ i, BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base (.product i)).base = BlsFpNeg.modulusWords
  squareMatch : BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base .squareModulus).base = BlsFpNeg.modulusWords
  oneValue : pack (readWords cpu.mem (constantRegion base .one) 6) = 2^384 % BlsFpNeg.modulus
  modulusValue : ∀ i : Bool, let r := constantRegion base (if i then .squareModulus else .multiplyModulus)
    pack (readWords cpu.mem r 6) = BlsFpNeg.modulus ∧
    cpu.mem.read64 (r.base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse ∧
    r.base.toNat % 8 = 0
  squaresValue : ∀ i : Bool, let r := constantRegion base (if i then .squareSquared else .multiplySquared)
    pack (readWords cpu.mem r 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ i p, (constantRegion base i).Contains p → cpu.mem.canRead p 1 = true
  readBase : ∀ p, (baseRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readExponent : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readResult : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackAligned : cpu.spAligned = true
  baseAligned : (baseRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

def Environment {base : Word} (c : Call base) := BorrowEnvironment (parameters base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : Arm64.State) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  zero : out.readReg64 .x0 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬(parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem extent (base : Word) (i : Image) :
    (Image.program base i).base = (imageRegion base i).base ∧
    (Image.program base i).code.length ≤ (imageRegion base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | multiply i => exact BlsFp12MulStandard.ARM64.pow_extent (multiplyBase base) i
  | square i => exact square_extent (squareBase base) i

theorem image_extent (base : Word) (i : Image) :
    (Image.program base i).base = (imageRegion base i).base ∧
    (Image.program base i).code.length ≤ (imageRegion base i).bytes :=
  extent base i

private noncomputable def clipped {base : Word} (c : Call base) : Invocation base := by
  let sc := parameters base c.cpu
  refine { c with
    cpu := view sc c.cpu, placed := ?_,
    permissionScope := Crypto.BlsFp12Mul.ARM64.view_scoped sc c.cpu.mem,
    baseCanonical := ?_, subgroup := ?_, scalarMatch := ?_, productMatch := ?_, squareMatch := ?_,
    oneValue := ?_, modulusValue := ?_, squaresValue := ?_, readConstants := ?_, readBase := ?_,
    readExponent := ?_, readResult := ?_, writeResult := ?_, readStack := ?_, writeStack := ?_ }
  · intro i
    apply code_view (c.placed i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(extent base i).1]
    exact caller_region_contains_offset _ (c.codeValid i) j (Nat.lt_of_lt_of_le hj (extent base i).2)
  · intro i
    rw [view_mem, readFp6_view]
    exact c.baseCanonical i
  · rw [element_view]
    exact c.subgroup
  · intro i; rw [view_mem, default_view_read_words]; exact c.scalarMatch i
  · intro i; rw [view_mem, default_view_read_words]; exact c.productMatch i
  · rw [view_mem, default_view_read_words]; exact c.squareMatch
  · rw [readWords, view_mem, readWords_view]; exact c.oneValue
  · intro i; simp only [readWords, view_mem, readWords_view, restricted_read64]; exact c.modulusValue i
  · intro i; simp only [readWords, view_mem, readWords_view]; exact c.squaresValue i
  · exact fun i p h => restrict_byte_read (.inl (.inr (.inl ⟨i,h⟩))) (c.readConstants i p h)
  · exact fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readBase p h)
  · exact fun p h => restrict_byte_read (.inl (.inr (.inr (.inr h)))) (c.readExponent p h)
  · exact fun p h => restrict_byte_read (.inr (.inl h)) (c.readResult p h)
  · exact fun p h => restrict_byte_write (.inl h) (c.writeResult p h)
  · exact fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
  · exact fun p h => restrict_byte_write (.inr h) (c.writeStack p h)

/-- A parent can run this child under the permissions of its own declared regions. -/
theorem scoped_entry {base : Word} (c : Call base) :
    ∃ d : Invocation base, d.cpu = view (parameters base c.cpu) c.cpu :=
  ⟨clipped c, rfl⟩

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
    ∃ out events, Scheduled c env events out ∧ Result c out ∧ events.length ≤ stepBound ∧
      Observe.Call (clipped c) events ∧
      ∀ event ∈ events, CallAccess (parameters base c.cpu) (observedAccessEvent event) := by
  let sc := parameters base c.cpu
  obtain ⟨s, events, walk, bare, trace⟩ := serial (clipped c)
  have rights := walk.borrowed_accesses (clipped c).permissionScope
  obtain ⟨actual, path, endpoint, frame⟩ :=
    restore_linked_path walk c.cpu (show (clipped c).cpu = view sc c.cpu from rfl)
  obtain ⟨out, run, cpu, cells⟩ := schedule_owned path env rights 0 c.cpu rfl (fun _ _ => rfl)
  have project : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have bytes : SameCellsOn sc.protected s.mem (view sc out).mem := by
    rw [endpoint]
    intro p held
    simp only [view_mem,BlsFp6Mul.RISCV64.restrictMem,cells p held]
  have result := transport_result (c := clipped c) (out := view sc out) project bytes bare
  have value := result.value
  change values (view sc out).mem (resultRegion c.cpu).base =
    reference (element (view sc c.cpu).mem (baseRegion c.cpu).base)
      ((view sc c.cpu).mem.read64 (exponentRegion c.cpu).base) at value
  rw [values_view,element_view,view_mem,restricted_read64] at value
  refine ⟨out,events,⟨run,scheduledFPCR run,actual,path,frame⟩,
    ⟨value,result.pc,?_,result.live,result.status,fun p held away => (cells p held).symm.trans (frame p away)⟩,trace.bounded,trace,rights⟩
  refine ⟨?_,result.sp,result.platform.vectors,result.platform.fpsr,result.platform.thread⟩
  funext i
  fin_cases i
  · exact result.platform.register
  · exact result.saved 2
  · exact result.saved 3
  · exact result.saved 4
  · exact result.saved 5
  · exact result.saved 6
  · exact result.saved 7
  · exact result.saved 8
  · exact result.saved 9
  · exact result.saved 10
  · exact result.saved 11
  · exact result.saved 0
  · exact result.saved 1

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
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => Scheduled c env events out
  costed := fun {base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_fp12_cyclotomic_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, schedule, result, bound, _, access⟩ := realize c env
    exact ⟨out, events, schedule, bound, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, _, traceA, _⟩ := realize a envA
    obtain ⟨outB, f, scheduleB, _, _, traceB, _⟩ := realize b envB
    have same' : SamePublic (clipped a).cpu (clipped b).cpu := by
      refine ⟨same.pc,same.result,same.input,same.exponentAddress,?_,same.stack,same.returnAddress⟩
      change (view _ a.cpu).mem.read64 (exponentRegion a.cpu).base =
        (view _ b.cpu).mem.read64 (exponentRegion b.cpu).base
      rw [view_mem,view_mem,restricted_read64,restricted_read64]
      exact same.exponentWord
    rw [← traceA.public_trace same' traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal
end bls_fp12_cyclotomic_pow
end Crypto.BlsFp12CyclotomicPow.ARM64.Ambient
