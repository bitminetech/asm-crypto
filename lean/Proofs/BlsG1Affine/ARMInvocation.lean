import Proofs.BlsG1Affine.ARMLinked
import Proofs.BlsG1Affine.Layout
import Proofs.BlsG1Affine.Arithmetic

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

abbrev Inverse := Crypto.BlsFpInverse.ARM64.Standard.Image

def stackBytes : Nat := 1280

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨s.readReg64 .x0, s.sp - 240#64, s.readReg64 .x1, regionSlice (frame s) 0 1040⟩

def saved (s : State) : Region := regionSlice (frame s) 1184 96

def inputArea (s : State) : Region := (layout s).region .input
def outputArea (s : State) : Region := (layout s).region .output

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def inverseBase (base : Address) : Address := childBase base arm64InverseDelta

theorem multiply_address (base : Address) :
    childBase base arm64MultiplyDelta = Crypto.BlsFpInverse.ARM64.Standard.mulAt (inverseBase base) := by
  unfold childBase inverseBase Crypto.BlsFpInverse.ARM64.Standard.mulAt Crypto.BlsFpInverse.ARM64.Standard.powAt
    Crypto.BlsFpPow.ARM64.Standard.productBase
  simp only [BitVec.add_assoc]
  have delta : BitVec.ofInt 64 arm64MultiplyDelta =
      BitVec.ofInt 64 arm64InverseDelta + (BitVec.ofInt 64 Crypto.BlsFpInverse.Standard.arm64PowDelta +
        BitVec.ofInt 64 Crypto.BlsFpPow.Standard.arm64MulDelta) := by decide +kernel
  rw [delta]
  simp only [childBase, BitVec.add_assoc]

def constantMember (base p : Address) : Prop :=
  Crypto.BlsFpInverse.ARM64.Standard.constantsMember (inverseBase base) p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ (inputArea s).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

def inputWords (s : State) (i : Fin 3) :=
  readWords s.mem ((Operand.input i).address (layout s))

def inputPoint (s : State) : Crypto.BlsG1Neg.Point :=
  ⟨(inputWords s 0).bytes, (inputWords s 1).bytes, (inputWords s 2).bytes⟩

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
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (inverseBase base)).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantMember base p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  canonical : Crypto.BlsG1Neg.Valid (inputPoint cpu)
  exponentValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (inverseBase base)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).base = modulusWords
  inverseValue : cpu.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) : (layout s).region .temporary = regionSlice (frame s) 1040 144 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1040 ≤ 1280; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).region .temporary).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1040 + 144 ≤ 1280; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 144 ≤ 1280; decide)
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
        (by decide) (by change 1040 + 144 ≤ 1280; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsG1Affine.ARM64
