import Proofs.BlsFp2Sgn0.ARMTrace
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.BlsFp2SignBit.ARM64 (transport_abi)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

structure AmbientInvocation (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (routineImage arm64Instructions base).CodeLoaded cpu.mem
  canonicalLoaded : (canonicalImage base).CodeLoaded cpu.mem
  multiplyLoaded : (multiplyImage base).CodeLoaded cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAligned : cpu.spAligned = true
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (constantPool base).base.toNat % 8 = 0
  wrapperValid : (codeRegion base).Valid
  canonicalValid : (canonicalCode base).Valid
  multiplyValid : (multiplyCode base).Valid
  poolValid : (constantPool base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readWords cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readWords cpu.mem (coefficient cpu true).base).value < modulus
  modulusMatch : readWords cpu.mem (constantPool base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 negInverse

def AmbientInvocation.Environment {base : Word} (c : AmbientInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

private theorem readWords_view (sc : BorrowScope) (s : State) (p : Word) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base where
  cpu := view (scope base c.cpu) c.cpu
  pc := c.pc
  live := c.live
  wrapperLoaded := code_view c.wrapperLoaded (by
    intro i fits
    exact .inl (.inl (caller_region_contains_offset _ c.wrapperValid i
      (by change i < 172 at fits; exact fits))))
  canonicalLoaded := code_view c.canonicalLoaded (by
    intro i fits
    exact .inl (.inr (.inl (caller_region_contains_offset _ c.canonicalValid i
      (by change i < 92 at fits; exact fits)))))
  multiplyLoaded := code_view c.multiplyLoaded (by
    intro i fits
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ c.multiplyValid i
      (by change i < 1824 at fits; exact fits))))))
  returnAligned := c.returnAligned
  stackAligned := c.stackAligned
  inputAligned := c.inputAligned
  outputAligned := c.outputAligned
  poolAligned := c.poolAligned
  wrapperValid := c.wrapperValid
  canonicalValid := c.canonicalValid
  multiplyValid := c.multiplyValid
  poolValid := c.poolValid
  stackValid := c.stackValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  separated := c.separated
  stackOutput := c.stackOutput
  readInput := fun p h => restrict_byte_read (.inl (.inr (.inr (.inr (.inr h))))) (c.readInput p h)
  readPool := fun p h => restrict_byte_read (.inl (.inr (.inr (.inr (.inl h))))) (c.readPool p h)
  readStack := fun p h => restrict_byte_read (.inr (.inl h)) (c.readStack p h)
  writeStack := fun p h => restrict_byte_write (.inl h) (c.writeStack p h)
  writeOutput := fun p h => restrict_byte_write (.inr h) (c.writeOutput p h)
  lowCanonical := (readWords_view _ _ _).symm ▸ c.lowCanonical
  highCanonical := (readWords_view _ _ _).symm ▸ c.highCanonical
  modulusMatch := (readWords_view (scope base c.cpu) c.cpu (constantPool base).base).trans c.modulusMatch
  inverseMatch := (restricted_read64 _ _ _).trans c.inverseMatch
  permissions := view_scoped _ _

structure AmbientResult {base : Word} (c : AmbientInvocation base) (final : State) : Prop where
  value : final.mem.read64 (outputRegion c.cpu).base =
    reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
      (readWords c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : final.readReg64 .x0 = 0#64
  returns : final.pc = c.cpu.readReg64 .lr
  running : final.status = .Running
  abi : ModeledCPUABI c.cpu final
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem run_call {base : Word} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ a b d e f h mid last out, FullPath (clipped c) a b d e f h mid last ∧
      LinkedSchedule (imageAt base) env 0 c.cpu (observations a b d e f h) out ∧
      (observations a b d e f h).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ event ∈ observations a b d e f h, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let call := clipped c
  obtain ⟨a, b, d, e, f, h, mid, last, path⟩ := full_path call
  have checked := path.route.result path.original path.linked
  have access := path.linked.borrowed_accesses call.permissions
  obtain ⟨serial, actual, projected, frame⟩ := restore_linked_path path.linked c.cpu rfl
  obtain ⟨out, scheduled, regs, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  have finalRegs : CPUProjection (finished last) = CPUProjection out := by
    rw [projected]
    exact regs
  have finalWord : out.mem.read64 (outputRegion c.cpu).base = serial.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (cells _ (.inr (.inr (caller_region_contains_offset _ c.outputValid _ i.isLt)))).symm
  have word := checked.value
  change (finished last).mem.read64 (outputRegion c.cpu).base =
    reference (readWords (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu false).base).bytes
      (readWords (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu true).base).bytes at word
  rw [projected, view_mem, restricted_read64, readWords_view, readWords_view] at word
  refine ⟨a, b, d, e, f, h, mid, last, out, path, scheduled, path.bounded,
    ⟨finalWord.trans word, (congrArg (fun s : State => s.readReg64 .x0) finalRegs).symm.trans checked.statusCode,
      (congrArg State.pc finalRegs).symm.trans checked.returns,
      (congrArg State.status finalRegs).symm.trans checked.running,
      transport_abi checked.abi rfl finalRegs,
      fun p held outside => (cells p held).symm.trans (frame p outside)⟩, access⟩

def AmbientSamePublic {base : Word} (a b : AmbientInvocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧
    a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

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

namespace bls_fp2_sgn0

def requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨a, b, d, e, f, h, mid, last, out, _, scheduled, bounded, result, allowed⟩ := run_call c env
    exact ⟨out, observations a b d e f h, scheduled, bounded, result,
      fun event seen access present => (List.mem_singleton.mp present).symm ▸ allowed event seen⟩
  · intro base a b envA envB same profile
    obtain ⟨a₁, b₁, d₁, e₁, f₁, h₁, _, _, outA, pA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, _, _, _, _, _, _, _, outB, pB, runB, _, _, _⟩ := run_call b envB
    have samePublic : SamePublic (clipped a) (clipped b) := same
    rw [← traces_equal samePublic pA pB] at runB
    exact ⟨outA, outB, observations a₁ b₁ d₁ e₁ f₁ h₁, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sgn0
end Crypto.BlsFp2Sgn0.ARM64
