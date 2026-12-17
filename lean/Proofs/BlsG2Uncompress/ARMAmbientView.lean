import Proofs.BlsG2Uncompress.ARMPairedSerial
import Proofs.BlsFp12Mul.ARMBorrowView

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure AmbientInvocation (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1824 ≤ cpu.sp.toNat
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ k, (literalArea base k).Valid
  alignedLiteral : ∀ k, (literalArea base k).base.toNat % 8 = 0
  stackOutput : (frame cpu).Disjoint (output cpu)
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea base k).Contains p → cpu.mem.canRead p 1 = true
  constants : Constants base cpu.mem


theorem readWords_view (sc : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem sc m) p = readWords m p := by
  simp only [readWords, restricted_read64]

theorem constants_view (base : Address) (sc : BorrowScope) (m : Arm64.Memory)
    (h : Constants base m) : Constants base (restrictMem sc m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [readWords_view] using h.one
  · simpa only [BlsFp6Neg.readFp2, readWords_view] using h.twistValue
  · intro op
    simpa only [readWords_view] using h.squareModulus op
  · simpa only [BlsFp2Mul.ARM64.readWords, restricted_read64] using h.squared
  · simpa only [readWords_view] using h.half
  · simpa only [readWords_view] using h.inverseExponent
  · simpa only [readWords_view] using h.radix
  · intro kind member
    simpa only [readWords_view] using h.directModulus kind member
  · intro kind member
    simpa only [restricted_read64] using h.mulInverse kind member
  · simpa only [readWords_view] using h.exponent
  · simpa only [readWords_view] using h.rootOne

private theorem fold_byte_count (chunks : List (Array UInt8)) (initial : Array UInt8) :
    (chunks.foldl (· ++ ·) initial).size = chunks.foldl (fun acc bytes => acc + bytes.size) initial.size := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons bytes chunks next => simp only [List.foldl_cons, next, Array.size_append]

private theorem routine_extent (base : Address) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun acc bytes => acc + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, fold_byte_count]

theorem image_base (base : Address) (i : Image) :
    (imageAt base i).base = (codeArea base i).base := by
  cases i with
  | wrapper => rfl
  | fromBytes i => cases i <;> rfl
  | multiply => rfl
  | add i => cases i <;> rfl
  | square i => cases i <;> rfl
  | sqrt i => cases i <;> rfl
  | sign i => exact sign_image_base base i
  | negate => rfl

theorem image_extent (base : Address) (i : Image) :
    (imageAt base i).code.length = (codeArea base i).bytes := by
  cases i with
  | wrapper => exact (routine_extent _ _).trans (by change _ = 788; decide +kernel)
  | fromBytes i =>
    cases i
    · exact (routine_extent _ _).trans (by change _ = 216; decide +kernel)
    · exact (routine_extent _ _).trans (by change _ = 1824; decide +kernel)
  | square i =>
    cases i with
    | wrapper => exact (routine_extent _ _).trans (by change _ = 152; decide +kernel)
    | subtract => exact (routine_extent _ _).trans (by change _ = 152; decide +kernel)
    | addition => exact (routine_extent _ _).trans (by change _ = 156; decide +kernel)
    | multiply => exact (routine_extent _ _).trans (by change _ = 1824; decide +kernel)
  | multiply =>
    change (BlsFp2MulStandard.ARM64.image (mulAt base)).code.length = 4720
    simp only [BlsFp2MulStandard.ARM64.image, Crypto.HMACSHA256.ARM64.programAt, List.length_map]
    decide +kernel
  | add i =>
    cases i with
    | wrapper => exact (routine_extent _ _).trans (by change _ = 64; decide +kernel)
    | scalar => exact (routine_extent _ _).trans (by change _ = 156; decide +kernel)
  | sqrt i =>
    cases i with
    | wrapper => exact (routine_extent _ _).trans (by change _ = 508; decide +kernel)
    | power => exact (routine_extent _ _).trans (by change _ = 504; decide +kernel)
    | inverse => exact (routine_extent _ _).trans (by change _ = 80; decide +kernel)
    | multiply => exact (routine_extent _ _).trans (by change _ = 1824; decide +kernel)
    | addition => exact (routine_extent _ _).trans (by change _ = 156; decide +kernel)
  | sign i => exact sign_image_size base i
  | negate => exact (routine_extent _ _).trans (by change _ = 240; decide +kernel)

theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, input, output, frame, Crypto.BlsFp12Mul.ARM64.view_reg,
    Crypto.BlsFp12Mul.ARM64.view_sp]

theorem inputBytes_view (sc : BorrowScope) (s : State) :
    inputBytes (view sc s) = inputBytes s := by
  simp only [inputBytes, input, view_reg, view_mem, readMemoryBytes, restricted_read8]

noncomputable def ambientInvocation {base : Address} (c : AmbientInvocation base) : Invocation base := by
  let v := view (scope base c.cpu) c.cpu
  have sv : scope base v = scope base c.cpu := scope_view _ _ _
  refine {
    cpu := v
    atEntry := c.atEntry
    live := c.live
    alignedPC := c.alignedPC
    alignedSP := c.alignedSP
    alignedReturn := ?_
    alignedInput := ?_
    alignedOutput := ?_
    stackAvailable := c.stackAvailable
    inputValid := ?_
    outputValid := ?_
    validCode := c.validCode
    validLiteral := c.validLiteral
    alignedLiteral := c.alignedLiteral
    stackOutput := ?_
    separated := ?_
    loaded := ?_
    readInput := ?_
    writeOutput := ?_
    readFrame := ?_
    writeFrame := ?_
    readLiteral := ?_
    constants := constants_view base (scope base c.cpu) c.cpu.mem c.constants
    permissions := ?_
  }
  · simpa only [v, view_reg] using c.alignedReturn
  · simpa only [v, input, view_reg] using c.alignedInput
  · simpa only [v, output, view_reg] using c.alignedOutput
  · simpa only [v, input, view_reg] using c.inputValid
  · simpa only [v, output, view_reg] using c.outputValid
  · simpa only [v, input, output, frame, view_reg, Crypto.BlsFp12Mul.ARM64.view_sp] using c.stackOutput
  · simpa only [sv] using c.separated
  · intro i
    apply code_view (c.loaded i)
    intro j bound
    rw [image_base]
    exact .inl (.inr (.inl ⟨i, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.validCode i) j (image_extent base i ▸ bound)⟩))
  · intro p hit
    apply restrict_byte_read _ (c.readInput p hit)
    exact .inl (.inl hit)
  · intro p hit
    apply restrict_byte_write _ (c.writeOutput p hit)
    exact .inl hit
  · intro p hit
    apply restrict_byte_read _ (c.readFrame p hit)
    exact .inr (.inr hit)
  · intro p hit
    apply restrict_byte_write _ (c.writeFrame p hit)
    exact .inr hit
  · intro k p hit
    apply restrict_byte_read _ (c.readLiteral k p hit)
    exact .inl (.inr (.inr ⟨k, hit⟩))
  · simpa only [v, view_mem, sv] using view_scoped (scope base c.cpu) c.cpu.mem

#print axioms ambientInvocation

#print axioms readWords_view
#print axioms constants_view
#print axioms image_base
#print axioms image_extent
#print axioms scope_view
#print axioms inputBytes_view

end Crypto.BlsG2Uncompress.ARM64
