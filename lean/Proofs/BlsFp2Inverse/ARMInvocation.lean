import Proofs.BlsFp2Inverse.ARMWrapper
import Proofs.BlsFp2Inverse.Layout
import Proofs.BlsFp2Mul.ScalarLayout
import Proofs.BlsFpInverse.ARMStandardInvocation

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)

abbrev InverseInvocation := Crypto.BlsFpInverse.ARM64.Standard.Invocation

def stackBytes : Nat := 1168

def layout (s : State) : Layout := ⟨s.readReg64 .x0, s.readReg64 .x1, s.sp - 128#64⟩
def frame (s : State) : Region := stackRegion s.sp stackBytes
def nestedFrame (s : State) : Region := regionSlice (frame s) 0 1040
def savedFrame (s : State) : Region := regionSlice (frame s) 1136 32

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 148⟩
  | .multiply => Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) .multiply
  | .add => Crypto.BlsFpAdd.ARM64.Standard.imageRegion (operationAt .add base)
  | .inverse => Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) .inverse
  | .power => Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) .power
  | .negate => ⟨operationAt .negate base, 136⟩

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def addConstants (base : Address) : Region :=
  Crypto.BlsFpAdd.ARM64.Standard.modulusRegion (operationAt .add base)

def negateConstants (base : Address) : Region :=
  ⟨operationAt .negate base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset, 48⟩

def constantsMember (base p : Address) : Prop :=
  Crypto.BlsFpInverse.ARM64.Standard.constantsMember (inverseAt base) p ∨
    (addConstants base).Contains p ∨ (negateConstants base).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantsMember base p ∨ (inputArea (layout s)).Contains p
  exclusive p := (outputArea (layout s)).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (layout cpu).input.toNat % 8 = 0
  alignedOutput : (layout cpu).output.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : (inputArea (layout cpu)).Valid
  validOutput : (outputArea (layout cpu)).Valid
  inputOutput : (inputArea (layout cpu)).Disjoint (outputArea (layout cpu))
  inputStack : (inputArea (layout cpu)).Disjoint (frame cpu)
  outputStack : (outputArea (layout cpu)).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea (inverseAt base)).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea (inverseAt base)).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea (inverseAt base)).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).Valid
  addConstantsValid : (addConstants base).Valid
  negateConstantsValid : (negateConstants base).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantsMember base p
  readInput : ∀ p, (inputArea (layout cpu)).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (outputArea (layout cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea (layout cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base p → cpu.mem.canRead p 1 = true
  canonical : (Crypto.BlsFp2Mul.coeffs cpu.mem (layout cpu).input).canonical
  exponentValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea (inverseAt base)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea (inverseAt base)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base = modulusWords
  addConstantsValue : readWords cpu.mem (addConstants base).base = modulusWords
  negateConstantsValue : readWords cpu.mem (negateConstants base).base = modulusWords
  inverseValue : cpu.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem temporary_slice (s : State) : temporaryArea (layout s) = regionSlice (frame s) 1040 96 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem temporary_inside {base : Address} (c : Invocation base) (p : Address)
    (hit : (temporaryArea (layout c.cpu)).Contains p) : (frame c.cpu).Contains p := by
  rw [temporary_slice] at hit
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1040 + 96 ≤ 1168; decide) p hit

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.validInput, c.validOutput, ?_, c.inputOutput, ?_, ?_⟩
  · rw [temporary_slice]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 96 ≤ 1168; decide)
  · exact fun p h => c.inputStack p ⟨h.1, temporary_inside c p h.2⟩
  · exact fun p h => c.outputStack p ⟨h.1, temporary_inside c p h.2⟩

theorem nested_temporary_apart {base : Address} (c : Invocation base) :
    (nestedFrame c.cpu).Disjoint (temporaryArea (layout c.cpu)) := by
  rw [temporary_slice]
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1040 + 96 ≤ 1168; decide)

end Crypto.BlsFp2Inverse.ARM64
