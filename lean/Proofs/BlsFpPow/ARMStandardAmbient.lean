import Proofs.BlsFpPow.ARMStandardScheduledValue
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

set_option maxRecDepth 20000
set_option maxHeartbeats 500000

namespace Crypto.BlsFpPow.ARM64.Standard.Ambient

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpPow.ARM64 (fullStack)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live view_scoped
  code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

structure Call (base : Word) where
  cpu : State
  live : cpu.status = .Running
  pc : cpu.pc = base
  wrapperLoaded : (imageAt base .wrapper).CodeLoaded cpu.mem
  productLoaded : (imageAt base .product).CodeLoaded cpu.mem
  validWrapper : (wrapperArea base).Valid
  validProduct : (productArea base).Valid
  validOne : (oneArea base).Valid
  validPool : (poolArea base).Valid
  validInput : (inputArea cpu).Valid
  validOutput : (outputArea cpu).Valid
  validExponent : (exponentArea cpu).Valid
  validStack : (fullStack cpu).Valid
  stackNonwrapping : 944 ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  stackInput : (fullStack cpu).Disjoint (inputArea cpu)
  stackOutput : (fullStack cpu).Disjoint (outputArea cpu)
  stackExponent : (fullStack cpu).Disjoint (exponentArea cpu)
  codeDisjoint : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  constantsDisjoint : ∀ p, (scope base cpu).exclusive p → ¬literalMember base p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (fullStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (fullStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : (tableInput cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : tableInput cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 negInverse
  canonical : (tableInput cpu.mem (inputArea cpu).base).value < modulus

private theorem scope_view (base : Word) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp]

private theorem readWords_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    readWords (restrictMem sc m) p = readWords m p := by
  simp only [readWords, restricted_read64]

private theorem image_size (base : Word) (image : Image) :
    (imageAt base image).code.length ≤
      (match image with | .wrapper => wrapperArea base | .product => productArea base).bytes := by
  cases image
  · change (imageAt 0#64 .wrapper).code.length ≤ (wrapperArea 0#64).bytes
    decide +kernel
  · simp only [imageAt, Crypto.BlsFpMul.ARM64.StandardPublic.program,
      Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, productArea, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion]
    decide +kernel

private noncomputable def clipped {base : Word} (c : Call base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    live := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.live
    pc := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.pc
    validWrapper := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validWrapper
    validProduct := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validProduct
    validOne := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validOne
    validPool := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validPool
    validInput := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validInput
    validOutput := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validOutput
    validExponent := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validExponent
    validStack := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.validStack
    stackNonwrapping := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.stackNonwrapping
    stackAligned := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.stackAligned
    returnAligned := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.returnAligned
    inputAligned := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.inputAligned
    outputAligned := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.outputAligned
    exponentAligned := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.exponentAligned
    outputInput := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.outputInput
    outputExponent := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.outputExponent
    stackInput := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.stackInput
    stackOutput := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.stackOutput
    stackExponent := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.stackExponent
    codeDisjoint := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.codeDisjoint
    constantsDisjoint := by simpa only [scope_view, inputArea, outputArea, exponentArea, fullStack, view_reg, view_sp, view_live, view_pc] using c.constantsDisjoint
    cpu := view sc c.cpu
    wrapperLoaded := ?_
    productLoaded := ?_
    inputRead := ?_
    outputWrite := ?_
    exponentRead := ?_
    stackRead := ?_
    stackWrite := ?_
    oneRead := ?_
    poolRead := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    canonical := ?_
    permissions := ?_ }
  · apply code_view c.wrapperLoaded
    intro i hi
    exact .inl (.inl (.inl (caller_region_contains_offset _ c.validWrapper i
      (lt_of_lt_of_le hi (image_size base .wrapper)))))
  · apply code_view c.productLoaded
    intro i hi
    exact .inl (.inl (.inr (caller_region_contains_offset _ c.validProduct i
      (lt_of_lt_of_le hi (image_size base .product)))))
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr hit)))) (c.inputRead p hit)
  · intro p hit
    exact restrict_byte_write (.inl hit) (c.outputWrite p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (c.exponentRead p hit)
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (c.stackRead p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (c.stackWrite p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inl (.inl hit)))) (c.oneRead p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inl (.inr hit)))) (c.poolRead p hit)
  · simpa only [tableInput, view_mem, readWords_view] using c.oneMatch
  · simpa only [tableInput, view_mem, readWords_view] using c.poolMatch
  · simpa only [view_mem, restricted_read64] using c.inverseMatch
  · simpa only [tableInput, inputArea, view_reg, view_mem, readWords_view] using c.canonical
  · rw [scope_view, view_mem]
    exact view_scoped _ _

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def Call.exponentWords {base : Word} (c : Call base) :=
  readWords c.cpu.mem (exponentArea c.cpu).base

structure SamePublic {base : Word} (c d : Call base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  exponentPointer : (exponentArea c.cpu).base = (exponentArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  exponent : c.exponentWords.value = d.exponentWords.value
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

def stackBound : Nat := 944

structure CallResult {base : Word} (c : Call base) (out : State) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (encoded c.exponentWords)
  returns : out.pc = c.cpu.readReg64 .lr
  active : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Word} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∃ serialOut, LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem ambient_run {base : Word} (c : Call base) (env : c.Environment)
    {smallOut : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (clipped c).cpu events smallOut)
    (result : FunctionalResult (clipped c) smallOut) :
    ∃ out, Scheduled c env events out ∧ CallResult c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let small := clipped c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clipped c).cpu = small.cpu from rfl, start, scope_view] using path.borrowed_accesses small.permissions
  obtain ⟨serial, full, endpoint, frame⟩ := restore_linked_path path c.cpu start
  obtain ⟨out, run, cpu, cells⟩ := full.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have outEq : readWords serial.mem (outputArea c.cpu).base = readWords out.mem (outputArea c.cpu).base :=
    read_words_of_cells _ _ _ c.validOutput (by change 48 ≤ 48; decide) (fun p h => cells p (.inr (.inl h)))
  have entryProjection : CPUProjection small.cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection smallOut = CPUProjection out := by rw [endpoint]; exact cpu
  have status (r : Arm64.Reg) : smallOut.readReg64 r = out.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun s : State => s.readReg64 r) endProjection
  refine ⟨out, ⟨run, serial, full, frame⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, owned⟩
  · have value := result.value
    change encoded (readWords smallOut.mem (outputArea small.cpu).base) =
      reference (encoded (readWords small.cpu.mem (inputArea small.cpu).base))
        (encoded (readWords small.cpu.mem (exponentArea small.cpu).base)) at value
    rw [start, endpoint] at value
    unfold resultBytes inputBytes Call.exponentWords
    rw [← outEq]
    simpa only [inputArea, exponentArea, outputArea, view_reg, view_mem, readWords_view] using value
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.active
  · exact (status _).symm.trans result.status
  · exact modeled_abi_of_projection c.cpu small.cpu smallOut out entryProjection endProjection result.abi
  · exact fun p held away => (cells p held).symm.trans (frame p away)

private theorem paired {base : Word} {a b : Call base} (same : SamePublic a b) :
    ∃ outA outB events, events.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) (clipped a).cpu events outA ∧
      LinkedExecution (imageAt base) (clipped b).cpu events outB ∧
      FunctionalResult (clipped a) outA ∧ FunctionalResult (clipped b) outB := by
  have exponent (c : Call base) : (clipped c).exponentWords = c.exponentWords := by
    change readWords (view (scope base c.cpu) c.cpu).mem (exponentArea (view (scope base c.cpu) c.cpu)).base = _
    simp only [Call.exponentWords, exponentArea, view_reg, view_mem, readWords_view]
  exact whole_paired (clipped a) (clipped b) ⟨same.stack, same.input⟩ same.exponentPointer
    same.output (by rw [exponent, exponent]; exact same.exponent) same.link

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := CallResult
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, value, _⟩ := paired self
    obtain ⟨out, run, result, owned⟩ := ambient_run c env path value
    exact ⟨out, events, run, count, result, fun e he p hp => (List.mem_singleton.mp hp).symm ▸ owned e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, pathA, pathB, valueA, valueB⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := ambient_run a envA pathA valueA
    obtain ⟨outB, runB, _, _⟩ := ambient_run b envB pathB valueB
    exact ⟨outA, outB, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.ARM64.Standard.Ambient
