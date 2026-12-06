import Proofs.KzgBlobToPoly.ARMCode
import Proofs.KzgFrFromBytes.ARMResult
import Proofs.KzgFrFromBytes.ARMPath
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8 restricted_read64)
open Arm64 (State)

namespace Parser
open Crypto.Kzg.FrFromBytes.ARM64

/-- The child bounds and the grants supplied by the enclosing invocation. -/
structure Passing (base : Word) (cpu : State) where
  live : cpu.status = .Running
  pc : cpu.pc = base
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radixMatch : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

theorem readLimbs_view (sc : BorrowScope) (mem : Arm64.Memory) (address : Word) :
    readLimbs (restrictMem sc mem) address = readLimbs mem address := by
  simp only [readLimbs, restricted_read64]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
noncomputable def projected {base : Word} {cpu : State} (h : Passing base cpu) : Invocation base where
  cpu := view (scope base cpu) cpu
  live := h.live
  pc := h.pc
  stackAligned := h.stackAligned
  savedAligned := h.savedAligned
  localAligned := h.localAligned
  returnAligned := h.returnAligned
  radixAligned := h.radixAligned
  outputAligned := h.outputAligned
  constantAligned := h.constantAligned
  codeValid := h.codeValid
  stackValid := h.stackValid
  inputValid := h.inputValid
  radixValid := h.radixValid
  outputValid := h.outputValid
  multiplyValid := h.multiplyValid
  constantsValid := h.constantsValid
  stackInput := h.stackInput
  outputInput := h.outputInput
  stackRadix := h.stackRadix
  stackOutput := h.stackOutput
  stackCode := h.stackCode
  stackMultiply := h.stackMultiply
  stackConstants := h.stackConstants
  outputCode := h.outputCode
  outputMultiply := h.outputMultiply
  outputConstants := h.outputConstants
  outputRadix := h.outputRadix
  image := code_view h.image (fun i hi => .inl (.inl (caller_region_contains_offset (codeRegion base) h.codeValid i hi)))
  multiplyImage := code_view h.multiplyImage (fun i hi => .inl (.inr (.inl (caller_region_contains_offset (multiplyRegion base) h.multiplyValid i hi))))
  readInput := fun p hit => restrict_byte_read (.inl (.inr (.inr (.inr (.inr hit))))) (h.readInput p hit)
  readRadix := fun p hit => restrict_byte_read (.inl (.inr (.inr (.inr (.inl hit))))) (h.readRadix p hit)
  readConstants := fun p hit => restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (h.readConstants p hit)
  readStack := fun p hit => restrict_byte_read (.inr (.inl hit)) (h.readStack p hit)
  writeStack := fun p hit => restrict_byte_write (.inl hit) (h.writeStack p hit)
  writeOutput := fun p hit => restrict_byte_write (.inr hit) (h.writeOutput p hit)
  radixMatch := by change (readLimbs (restrictMem _ cpu.mem) _).value = _; rw [readLimbs_view]; exact h.radixMatch
  constantsMatch := by change readLimbs (restrictMem _ cpu.mem) _ = _; rw [readLimbs_view]; exact h.constantsMatch
  inverseMatch := by change (restrictMem _ cpu.mem).read64 _ = _; rw [restricted_read64]; exact h.inverseMatch
  permissions := view_scoped _ _

theorem cells_view_exclusive (sc : BorrowScope) (mem : Arm64.Memory) (p : Word)
    (held : sc.exclusive p) : (restrictMem sc mem).cells p = mem.cells p := by
  have inScope : sc.protected p := .inr held
  unfold restrictMem restrictPerm
  simp only [inScope, held, if_true, decide_true, Bool.and_true]
  cases shape : mem.cells p with
  | none => rfl
  | some pair =>
    obtain ⟨perm, byte⟩ := pair
    cases perm with
    | none => rfl
    | some flags => cases flags <;> rfl

end Parser

end Crypto.Kzg.BlobToPoly.ARM64
