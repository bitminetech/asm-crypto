import Proofs.BlsFp12Inverse.ARMLinked
import Proofs.BlsFp12Inverse.Flow

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Inverse.ARM64 (childBase)

def stackBytes : Nat := 2416

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨fun g => match g with
    | .input => s.readReg64 .x0
    | .scratch => s.sp - 672#64
    | .result => s.readReg64 .x1,
    regionSlice (frame s) 0 1744⟩

def saved (s : State) : Region := regionSlice (frame s) 2320 96

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def multiplyBase (base : Address) : Address := childBase base arm64MulDelta
def inverseBase (base : Address) : Address := childBase base arm64InverseDelta

def constants (base : Address) : Region := BlsFp6MulStandard.ARM64.constantPool (multiplyBase base)
def squared (base : Address) : Region := BlsFp6MulStandard.ARM64.mulConstants (multiplyBase base)

def fpInverseBase (base : Address) : Address :=
  BlsFp2Inverse.ARM64.inverseAt (BlsFp6Inverse.ARM64.inverseBase (inverseBase base))

inductive ModulusUse where
  | multiply (op : BlsFp6MulStandard.ARM64.ScalarOp)
  | inverse (op : BlsFp2SquareStandard.Operation)
  | inverseAdd | inverseNegate
  | product | inverseProduct | negate | subtract | rotate (hi : Bool)

def pool (base : Address) : ModulusUse → Region
  | .multiply op => BlsFp6MulStandard.ARM64.scalarPool (multiplyBase base) op
  | .inverse op => BlsFp6Inverse.ARM64.squarePool (inverseBase base) op
  | .inverseAdd => BlsFp2Inverse.ARM64.addConstants (BlsFp6Inverse.ARM64.inverseBase (inverseBase base))
  | .inverseNegate => BlsFp2Inverse.ARM64.negateConstants (BlsFp6Inverse.ARM64.inverseBase (inverseBase base))
  | .product => constants base
  | .inverseProduct => BlsFp6Inverse.ARM64.constantPool (inverseBase base)
  | .negate => BlsFp6NegStandard.ARM64.modulusRegion (negBase base)
  | .subtract => BlsFp6SubStandard.ARM64.pool (subBase base)
  | .rotate hi => BlsFp2MulNrStandard.ARM64.pool (rotateChild base) hi

def constantMember (base p : Address) : Prop :=
  BlsFp6Inverse.ARM64.constantMember (inverseBase base) p ∨
    BlsFp6MulStandard.ARM64.constantMember (multiplyBase base) p ∨
    ∃ op, (pool base op).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ ((layout s).region .input).Contains p
  exclusive p := ((layout s).region .result).Contains p ∨ (frame s).Contains p

structure ConstantValues (base : Address) (m : Arm64.Memory) : Prop where
  inverseExponent : (readWords m (BlsFpInverse.ARM64.Standard.exponentArea (fpInverseBase base)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  inverseOne : (readWords m (BlsFpInverse.ARM64.Standard.oneArea (fpInverseBase base)).base).value =
    BlsFpPow.montgomeryOne
  inverseModulus : readWords m (BlsFpInverse.ARM64.Standard.modulusArea (fpInverseBase base)).base = modulusWords
  inverseWord : m.read64 ((BlsFpInverse.ARM64.Standard.modulusArea (fpInverseBase base)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  inverseSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords m (BlsFp6Inverse.ARM64.mulConstants (inverseBase base)).base 12) = modulus * modulus
  moduli : ∀ op, readWords m (pool base op).base = modulusWords
  squareWord : m.read64 ((pool base (.inverse .multiply)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  inverseProductWord : m.read64 ((pool base .inverseProduct).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  modulusValue : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (constants base).base 6) = modulus
  inverseValue : m.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (squared base).base 12) = modulus * modulus

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedBase : base.toNat % 8 = 0
  validPool : ∀ op, (pool base op).Valid
  alignedPool : ∀ op, (pool base op).base.toNat % 8 = 0
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : ((layout cpu).base .input).toNat % 8 = 0
  alignedOutput : ((layout cpu).base .result).toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : ((layout cpu).region .input).Valid
  validOutput : ((layout cpu).region .result).Valid
  inputOutput : ((layout cpu).region .input).Disjoint ((layout cpu).region .result)
  inputStack : ((layout cpu).region .input).Disjoint (frame cpu)
  outputStack : ((layout cpu).region .result).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  validConstants : (constants base).Valid
  alignedConstants : (constants base).base.toNat % 8 = 0
  validSquare : (squared base).Valid
  validInverseSquare : (BlsFp6Inverse.ARM64.mulConstants (inverseBase base)).Valid
  validExponent : (BlsFpInverse.ARM64.Standard.exponentArea (fpInverseBase base)).Valid
  alignedExponent : (BlsFpInverse.ARM64.Standard.exponentArea (fpInverseBase base)).base.toNat % 8 = 0
  validOne : (BlsFpInverse.ARM64.Standard.oneArea (fpInverseBase base)).Valid
  validModulus : (BlsFpInverse.ARM64.Standard.modulusArea (fpInverseBase base)).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantMember base p
  readInput : ∀ p, ((layout cpu).region .input).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, ((layout cpu).region .result).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, ((layout cpu).region .result).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  canonical : ∀ i, (coefficients (layout cpu) cpu.mem .input i).canonical
  constantValues : ConstantValues base cpu.mem

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) :
    (layout s).region .scratch = regionSlice (frame s) 1744 576 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1744 ≤ 2416; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).region .scratch).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1744 + 576 ≤ 2416; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1744 + 576 ≤ 2416; decide)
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
        (by decide) (by change 1744 + 576 ≤ 2416; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsFp12Inverse.ARM64
