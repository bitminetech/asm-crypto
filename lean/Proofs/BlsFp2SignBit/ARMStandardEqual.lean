import Proofs.BlsFp2SignBit.ARMStandardTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

structure AmbientInvocation (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (routineImage arm64Instructions base).CodeLoaded cpu.mem
  signLoaded : (signImage base).CodeLoaded cpu.mem
  canonicalLoaded : (canonicalImage base).CodeLoaded cpu.mem
  multiplyLoaded : (multiplyImage base).CodeLoaded cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAligned : cpu.spAligned = true
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (constantPool base).base.toNat % 8 = 0
  childPoolAligned : (childPool base).base.toNat % 8 = 0
  wrapperValid : (codeRegion base).Valid
  signValid : (signCode base).Valid
  canonicalValid : (canonicalCode base).Valid
  multiplyValid : (multiplyCode base).Valid
  poolValid : (constantPool base).Valid
  childPoolValid : (childPool base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readChildPool : ∀ p, (childPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readWords cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readWords cpu.mem (coefficient cpu true).base).value < modulus
  modulusMatch : readWords cpu.mem (constantPool base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 negInverse
  childModulusMatch : readWords cpu.mem (childPool base).base = modulusWords
  childInverseMatch : cpu.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 negInverse

def AmbientInvocation.Environment {base : Word} (c : AmbientInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure AmbientResult {base : Word} (c : AmbientInvocation base) (final : State) : Prop where
  value : final.mem.read64 (outputRegion c.cpu).base =
    reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
      (readWords c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : final.readReg64 .x0 = 0
  returns : final.pc = c.cpu.readReg64 .lr
  running : final.status = .Running
  abi : ModeledCPUABI c.cpu final
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p

private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base := by
  let sc := scope base c.cpu
  have input (p : Word) (h : (inputRegion c.cpu).Contains p) : sc.shared p :=
    .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have pool (p : Word) (h : (constantPool base).Contains p) : sc.shared p :=
    .inr (.inr (.inr (.inr (.inl h))))
  have childPoolHeld (p : Word) (h : (childPool base).Contains p) : sc.shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr h)))))
  refine {
    cpu := view sc c.cpu
    pc := ?_
    live := ?_
    wrapperLoaded := ?_
    signLoaded := ?_
    canonicalLoaded := ?_
    multiplyLoaded := ?_
    returnAligned := ?_
    stackAligned := ?_
    inputAligned := ?_
    outputAligned := ?_
    poolAligned := c.poolAligned
    childPoolAligned := c.childPoolAligned
    wrapperValid := c.wrapperValid
    signValid := c.signValid
    canonicalValid := c.canonicalValid
    multiplyValid := c.multiplyValid
    poolValid := c.poolValid
    childPoolValid := c.childPoolValid
    stackValid := ?_
    inputValid := ?_
    outputValid := ?_
    separated := ?_
    stackOutput := ?_
    readInput := ?_
    readPool := ?_
    readChildPool := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    lowCanonical := ?_
    highCanonical := ?_
    modulusMatch := ?_
    inverseMatch := ?_
    childModulusMatch := ?_
    childInverseMatch := ?_
    permissions := view_scoped sc c.cpu.mem }
  · exact c.pc
  · exact c.live
  · rw [view_mem]
    apply code_view c.wrapperLoaded
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.wrapperValid i hi))
  · rw [view_mem]
    apply code_view c.signLoaded
    intro i hi
    exact .inl (.inr (.inl (caller_region_contains_offset _ c.signValid i hi)))
  · rw [view_mem]
    apply code_view c.canonicalLoaded
    intro i hi
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ c.canonicalValid i hi))))
  · rw [view_mem]
    apply code_view c.multiplyLoaded
    intro i hi
    exact .inl (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.multiplyValid i hi)))))
  · simpa using c.returnAligned
  · exact c.stackAligned
  · simpa [inputRegion] using c.inputAligned
  · simpa [outputRegion] using c.outputAligned
  · exact c.stackValid
  · simpa [inputRegion] using c.inputValid
  · simpa [outputRegion] using c.outputValid
  · simpa [scope, outputRegion, inputRegion, stackRegion] using c.separated
  · simpa [stackRegion, outputRegion] using c.stackOutput
  · intro p h
    have hp : (inputRegion c.cpu).Contains p := by simpa [inputRegion] using h
    exact restrict_byte_read (.inl (input p hp)) (c.readInput p hp)
  · intro p h
    exact restrict_byte_read (.inl (pool p h)) (c.readPool p h)
  · intro p h
    exact restrict_byte_read (.inl (childPoolHeld p h)) (c.readChildPool p h)
  · intro p h
    exact restrict_byte_read (.inr (.inl h)) (c.readStack p h)
  · intro p h
    exact restrict_byte_write (.inl h) (c.writeStack p h)
  · intro p h
    have hp : (outputRegion c.cpu).Contains p := by simpa [outputRegion] using h
    exact restrict_byte_write (.inr hp) (c.writeOutput p hp)
  · simpa [coefficient, inputRegion, readWords, restricted_read64] using c.lowCanonical
  · simpa [coefficient, inputRegion, readWords, restricted_read64] using c.highCanonical
  · simpa [readWords, restricted_read64] using c.modulusMatch
  · simpa [restricted_read64] using c.inverseMatch
  · simpa [readWords, restricted_read64] using c.childModulusMatch
  · simpa [restricted_read64] using c.childInverseMatch

def AmbientSamePublic {base : Word} (a b : AmbientInvocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem clipped_cpu {base : Word} (c : AmbientInvocation base) :
    (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl

private theorem clipped_public {base : Word} {a b : AmbientInvocation base} (h : AmbientSamePublic a b) :
    SamePublic (clipped a) (clipped b) := by
  simpa only [SamePublic, clipped_cpu, view_reg] using h

private theorem clipped_scope {base : Word} (c : AmbientInvocation base) :
    scope base (clipped c).cpu = scope base c.cpu := by
  simp only [clipped_cpu, scope, inputRegion, outputRegion, stackRegion, view_reg]
  rfl

private theorem run_ambient {base : Word} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ a b d e f h mid last out, FullPath (clipped c) a b d e f h mid last ∧
      LinkedSchedule (imageAt base) env 0 c.cpu (observations a b d e f h) out ∧
      (observations a b d e f h).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ event ∈ observations a b d e f h, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨a, b, d, e, f, h, mid, last, path⟩ := full_path (clipped c)
  have status := return_status path.route.linked path.grants path.route.stack
  have result := path.route.result path.grants path.original status path.linked
  have allowed := path.linked.borrowed_accesses (clipped c).permissions
  rw [clipped_scope] at allowed
  obtain ⟨serial, ambient, projected, outside⟩ := restore_linked_path path.linked c.cpu (clipped_cpu c)
  obtain ⟨out, execution, regs, cells⟩ := ambient.scheduled_owned env allowed 0 c.cpu rfl (fun _ _ => rfl)
  have initial : CPUProjection (clipped c).cpu = CPUProjection c.cpu := by rw [clipped_cpu]; rfl
  have final : CPUProjection (finished last) = CPUProjection out := by rw [projected]; exact regs
  have value : out.mem.read64 (outputRegion c.cpu).base = serial.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (cells _ (.inr (.inr (caller_region_contains_offset _ c.outputValid _ i.isLt)))).symm
  refine ⟨a, b, d, e, f, h, mid, last, out, path, execution, path.bounded, ?_, allowed⟩
  refine ⟨?_, ?_, ?_, ?_, transport_abi result.abi initial final, ?_⟩
  · rw [value]
    simpa [projected, clipped_cpu, outputRegion, coefficient, inputRegion, readWords, restricted_read64] using result.value
  · exact (show out.readReg64 .x0 = (finished last).readReg64 .x0 from by
      simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 .x0) final).symm).trans result.statusCode
  · have link : (clipped c).cpu.readReg64 .lr = c.cpu.readReg64 .lr := by
      simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 .lr) initial)
    exact (congrArg State.pc final).symm.trans (result.returns.trans link)
  · exact (congrArg State.status final).symm.trans result.running
  · exact fun p held away => (cells p held).symm.trans (outside p away)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := AmbientResult
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := AmbientSamePublic

namespace bls_fp2_sign_bit

def requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨a, b, d, e, f, h, mid, last, out, _, scheduled, bounded, result, allowed⟩ := run_ambient c env
    exact ⟨out, observations a b d e f h, scheduled, bounded, result,
      fun event seen access present => (List.mem_singleton.mp present).symm ▸ allowed event seen⟩
  · intro base a b envA envB same profile
    obtain ⟨a₁, b₁, d₁, e₁, f₁, h₁, _, _, outA, pA, runA, _, _, _⟩ := run_ambient a envA
    obtain ⟨_, _, _, _, _, _, _, _, outB, pB, runB, _, _, _⟩ := run_ambient b envB
    rw [← traces_equal (clipped_public same) pA pB] at runB
    exact ⟨outA, outB, observations a₁ b₁ d₁ e₁ f₁ h₁, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.ARM64.StandardCall
