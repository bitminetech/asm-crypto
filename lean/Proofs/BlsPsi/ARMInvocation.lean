import Proofs.BlsPsi.ARMLinked
import Proofs.BlsPsi2.Layout
import Proofs.BlsPsi.Arithmetic

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsPsi2 (stateArea)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)

def stackBytes : Nat := 1936

def pointArea (s : State) : Region := stateArea (s.readReg64 .x0)
def resultArea (s : State) : Region := stateArea (s.readReg64 .x1)
def frame (s : State) : Region := stackRegion s.sp stackBytes
def affineFrame (s : State) : Region := regionSlice (frame s) 0 1552
def scratch (s : State) : Region := regionSlice (frame s) 1552 288
def saved (s : State) : Region := regionSlice (frame s) 1840 96

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def multipliersArea (base : Address) : Region := ⟨childBase base arm64MultipliersDelta,192⟩
def oneArea (base : Address) : Region := ⟨childBase base arm64OneDelta+56#64,48⟩

def constantMember (base p : Address) : Prop :=
  (multipliersArea base).Contains p ∨ (oneArea base).Contains p ∨
    Crypto.BlsG2Affine.ARM64.constantMember (affineAt base) p ∨
    (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).Contains p ∨
    (Crypto.BlsFp2MulStandard.ARM64.squared (multiplyAt base)).Contains p ∨
    (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ (pointArea s).Contains p
  exclusive p := (resultArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedPoint : (pointArea cpu).base.toNat % 8 = 0
  alignedResult : (resultArea cpu).base.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  pointValid : (pointArea cpu).Valid
  stackPoint : (frame cpu).Disjoint (pointArea cpu)
  resultValid : (resultArea cpu).Valid
  stackResult : (frame cpu).Disjoint (resultArea cpu)
  resultPoint : (resultArea cpu).Disjoint (pointArea cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readPoint : ∀ p, (pointArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (resultArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantMember base p
  canonical : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint cpu.mem (pointArea cpu).base)
  multipliersValid : (multipliersArea base).Valid
  multipliersAligned : (multipliersArea base).base.toNat % 8 = 0
  xMultiplierValue : Crypto.BlsPsi2.readCoordinate cpu.mem (multipliersArea base).base = xMultiplier
  yMultiplierValue : Crypto.BlsPsi2.readCoordinate cpu.mem ((multipliersArea base).base+96#64) = yMultiplier
  oneValid : (oneArea base).Valid
  oneValue : (readWords cpu.mem (oneArea base).base).value = Crypto.BlsPsi2.montgomeryOne
  mulSquareValid : (Crypto.BlsFp2MulStandard.ARM64.squared (multiplyAt base)).Valid
  mulSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords cpu.mem (Crypto.BlsFp2MulStandard.ARM64.squared (multiplyAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus
  mulPoolValid : (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).Valid
  mulModulus : readWords cpu.mem (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base = modulusWords
  mulInverse : cpu.mem.read64 ((Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negPoolValid : (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).Valid
  negPool : readWords cpu.mem (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base = modulusWords
  affineSquareValid : (Crypto.BlsG2Affine.ARM64.mulConstants (affineAt base)).Valid
  affineExponentValid : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponentAligned : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base.toNat % 8 = 0
  affineOneValid : (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineModulusValid : (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponent : (readWords cpu.mem (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      EthLib.Cryptography.Bls.Fp.modulus - 2
  affineOne : (readWords cpu.mem (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      Crypto.BlsFpPow.montgomeryOne
  affineModulus : readWords cpu.mem (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base = modulusWords
  affineInverse : cpu.mem.read64 ((BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base+48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords cpu.mem (BlsG2Affine.ARM64.mulConstants (affineAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus

  affineMulPoolValid : (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).Valid
  affineInverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineInverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineSquarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).Valid
  affineMulPoolValue : readWords cpu.mem (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).base =
    Crypto.BlsFpNeg.modulusWords
  affineMulPoolInverse : cpu.mem.read64 ((Crypto.BlsG2Affine.ARM64.mulPool
    (affineAt base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineInverseAddValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineInverseNegateValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineSquarePoolValue : ∀ op, readWords cpu.mem (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).base = Crypto.BlsFpNeg.modulusWords

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  point : s.readReg64 .x0 = t.readReg64 .x0
  result : s.readReg64 .x1 = t.readReg64 .x1
  continuation : s.readReg64 .lr = t.readReg64 .lr

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem scratch_shape (s : State) : scratch s = stateArea (s.sp-384#64) := by
  unfold scratch frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_valid {base : Address} (c : Invocation base) : (scratch c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1552+288 ≤ 1936; decide)

theorem scratch_inside {base : Address} (c : Invocation base) {p : Address} :
    (scratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1552+288 ≤ 1936; decide) p

theorem affine_frame_shape (s : State) :
    affineFrame s = stackRegion (s.sp-384#64) Crypto.BlsG2Affine.ARM64.stackBytes := by
  change (⟨s.sp-1936#64+0#64,1552⟩ : Region) = ⟨s.sp-384#64-1552#64,1552⟩
  congr 1
  bv_omega

end Crypto.BlsPsi.ARM64
