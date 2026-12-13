import Proofs.BlsG2Affine.ARMLinked
import Proofs.BlsG2Affine.Layout
import Proofs.BlsFp2MulStandard.ARMInvocation
import Proofs.BlsG2Affine.Arithmetic

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

abbrev Inverse := Crypto.BlsFp2Inverse.ARM64.Image

def stackBytes : Nat := 1552

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨s.readReg64 .x0, s.sp - 384#64, s.readReg64 .x1, regionSlice (frame s) 0 1168⟩

def saved (s : State) : Region := regionSlice (frame s) 1456 96

def inputArea (s : State) : Region := (layout s).region .input
def outputArea (s : State) : Region := (layout s).region .output

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def mulConstants (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.squared (childBase base arm64MultiplyDelta)

def mulPool (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.constants (childBase base arm64MultiplyDelta)

def inverseBase (base : Address) : Address := childBase base arm64InverseDelta

def squareBase (base : Address) : Address := childBase base arm64SquareDelta

def constantMember (base p : Address) : Prop :=
  Crypto.BlsFp2Inverse.ARM64.constantsMember (inverseBase base) p ∨ ((mulConstants base).Contains p ∨
    (mulPool base).Contains p ∨ ∃ op,
    (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).Contains p)

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ (inputArea s).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

def inputPoint (s : State) : Crypto.BlsG2Neg.Point :=
  let point := (Crypto.BlsFp6Neg.readFp6 s.mem (layout s).inputBase).bytes
  ⟨point.c0, point.c1, point.c2⟩

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (layout cpu).inputBase.toNat % 8 = 0
  alignedOutput : (layout cpu).outputBase.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : (inputArea cpu).Valid
  validOutput : (outputArea cpu).Valid
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  mulPoolValid : (mulPool base).Valid
  validSquare : (mulConstants base).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  squarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantMember base p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  canonical : Crypto.BlsG2Neg.Valid (inputPoint cpu)
  exponentValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseAddValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  inverseNegateValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  squarePoolValue : ∀ op, readWords cpu.mem (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).base = modulusWords
  inverseValue : cpu.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  mulPoolValue : readWords cpu.mem (mulPool base).base = modulusWords
  mulPoolInverse : cpu.mem.read64 ((mulPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (mulConstants base).base 12) = modulus * modulus

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) : (layout s).region .temporary = regionSlice (frame s) 1168 288 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1168 ≤ 1552; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).region .temporary).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1168 + 288 ≤ 1552; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1168 + 288 ≤ 1552; decide)
    · exact c.validOutput
  · intro g h ne p both
    cases g <;> cases h
    all_goals first
      | exact ne rfl
      | exact c.inputOutput p both
      | exact c.inputOutput p both.symm
      | exact c.inputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.inputStack p ⟨both.2, work_inside c p both.1⟩
      | exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
  · intro g p both
    cases g
    · exact c.inputStack p ⟨both.2, child_inside c p both.1⟩
    · rw [work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1168 + 288 ≤ 1552; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsG2Affine.ARM64
