import Proofs.BlsClearCofactor.ARMOutcome
import Proofs.BlsG2MulNegX.ARMResources
import Proofs.BlsPsi.ARMInvocation
import Proofs.BlsPsi2.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Neg.ARM64 (fpModulus)
open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool oneRegion)

def imageAt (base : Word) (i : Image) := i.program base
def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base,240⟩
  | .signed i => BlsG2MulNegX.ARM64.imageRegion (target base .signed) i
  | .add i => BlsG2Add.ARM64.imageRegion (target base .add) i
  | .neg .wrapper => BlsG2Neg.ARM64.wrapperRegion (target base .neg)
  | .neg .callee => BlsG2Neg.ARM64.fpCode (target base .neg)
  | .psi i => BlsPsi.ARM64.codeArea (target base .psi) i
  | .psi2 i => BlsPsi2.ARM64.codeArea (target base .psi2) i

section Signed
open Crypto.BlsG2MulNegX.ARM64 (parameter sourceAt)
structure SignedTables (base : Word) (m : Arm64.Memory) : Prop where
  valid : ∀ i, i ≠ .point → (sourceAt base 0 i).Valid
  parameterMatches : (Crypto.P256.ModAdd.ARM64.readLimbs m (parameter base)).value =
    EthLib.Cryptography.Bls.blsX
  modulusMatches : readWords m (sourceAt base 0 .modulus).base = modulusWords
  inverseMatches : m.read64 ((sourceAt base 0 .modulus).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords m (sourceAt base 0 .squared).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModuli : ∀ op, readWords m (sourceAt base 0 (.square op)).base = modulusWords
  squareInverse : m.read64 ((sourceAt base 0 (.square .multiply)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneMatches : (readWords m (sourceAt base 0 .one).base).value = 2^384 % modulus
  negModulus : readWords m (sourceAt base 0 .negModulus).base = modulusWords
end Signed

section Psi
open Crypto.BlsPsi Crypto.BlsPsi.ARM64
structure PsiTables (base : Word) (m : Arm64.Memory) : Prop where
  multipliersValid : (multipliersArea base).Valid
  multipliersAligned : (multipliersArea base).base.toNat % 8 = 0
  xMultiplierValue : Crypto.BlsPsi2.readCoordinate m (multipliersArea base).base = xMultiplier
  yMultiplierValue : Crypto.BlsPsi2.readCoordinate m ((multipliersArea base).base+96#64) = yMultiplier
  oneValid : (oneArea base).Valid
  oneValue : (readWords m (oneArea base).base).value = Crypto.BlsPsi2.montgomeryOne
  mulSquareValid : (Crypto.BlsFp2MulStandard.ARM64.squared (multiplyAt base)).Valid
  mulSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords m (Crypto.BlsFp2MulStandard.ARM64.squared (multiplyAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus
  mulPoolValid : (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).Valid
  mulModulus : readWords m (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base = modulusWords
  mulInverse : m.read64 ((Crypto.BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negPoolValid : (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).Valid
  negPool : readWords m (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base = modulusWords
  affineSquareValid : (Crypto.BlsG2Affine.ARM64.mulConstants (affineAt base)).Valid
  affineExponentValid : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponentAligned : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base.toNat % 8 = 0
  affineOneValid : (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineModulusValid : (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponent : (readWords m (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      EthLib.Cryptography.Bls.Fp.modulus - 2
  affineOne : (readWords m (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      Crypto.BlsFpPow.montgomeryOne
  affineModulus : readWords m (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base = modulusWords
  affineInverse : m.read64 ((BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base+48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords m (BlsG2Affine.ARM64.mulConstants (affineAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus
  affineMulPoolValid : (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).Valid
  affineInverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineInverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineSquarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).Valid
  affineMulPoolValue : readWords m (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).base =
    Crypto.BlsFpNeg.modulusWords
  affineMulPoolInverse : m.read64 ((Crypto.BlsG2Affine.ARM64.mulPool
    (affineAt base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineInverseAddValue : readWords m (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineInverseNegateValue : readWords m (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineSquarePoolValue : ∀ op, readWords m (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).base = Crypto.BlsFpNeg.modulusWords
end Psi

section Psi2
open Crypto.BlsPsi2 Crypto.BlsPsi2.ARM64
structure Psi2Tables (base : Word) (m : Arm64.Memory) : Prop where
  scalarValid : (scalarArea base).Valid
  scalarAligned : (scalarArea base).base.toNat % 8 = 0
  scalarValue : (readWords m (scalarArea base).base).value = scalar
  oneValid : (oneArea base).Valid
  oneValue : (readWords m (oneArea base).base).value = montgomeryOne
  mulPoolValid : (Crypto.BlsFp2MulFpStandard.ARM64.pool (multiplyAt base)).Valid
  mulModulus : readWords m (Crypto.BlsFp2MulFpStandard.ARM64.pool (multiplyAt base)).base = modulusWords
  mulInverse : m.read64 ((Crypto.BlsFp2MulFpStandard.ARM64.pool (multiplyAt base)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  mulPoolAligned : (Crypto.BlsFp2MulFpStandard.ARM64.pool (multiplyAt base)).base.toNat % 8 = 0
  negPoolAligned : (Crypto.BlsFp2NegStandard.ARM64.modulusRegion (negateAt base)).base.toNat % 8 = 0
  negPoolValid : (Crypto.BlsFp2NegStandard.ARM64.modulusRegion (negateAt base)).Valid
  negPool : readWords m (Crypto.BlsFp2NegStandard.ARM64.modulusRegion (negateAt base)).base = modulusWords
  affineSquareValid : (Crypto.BlsG2Affine.ARM64.mulConstants (affineAt base)).Valid
  affineExponentValid : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponentAligned : (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base.toNat % 8 = 0
  affineOneValid : (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineModulusValid : (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).Valid
  affineExponent : (readWords m (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      EthLib.Cryptography.Bls.Fp.modulus - 2
  affineOne : (readWords m (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      Crypto.BlsFpPow.montgomeryOne
  affineModulus : readWords m (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base = modulusWords
  affineInverse : m.read64 ((BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base+48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineSquare : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords m (BlsG2Affine.ARM64.mulConstants (affineAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus
  affineMulPoolValid : (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).Valid
  affineInverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineInverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).Valid
  affineSquarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).Valid
  affineMulPoolValue : readWords m (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).base =
    Crypto.BlsFpNeg.modulusWords
  affineMulPoolInverse : m.read64 ((Crypto.BlsG2Affine.ARM64.mulPool
    (affineAt base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineInverseAddValue : readWords m (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineInverseNegateValue : readWords m (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineSquarePoolValue : ∀ op, readWords m (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).base = Crypto.BlsFpNeg.modulusWords
end Psi2

structure AddTables (base : Word) (m : Arm64.Memory) : Prop where
  poolValid : (constantPool base).Valid
  squaredValid : (squaredPool base).Valid
  modulusMatches : readWords m (constantPool base).base = modulusWords
  inverseMatches : m.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords m (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  squareModuli : ∀ operation, readWords m (squarePool base operation).base = modulusWords
  squareInverse : m.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  oneMatches : (readWords m (oneRegion base).base).value = 2^384 % modulus

def constants (base p : Word) : Prop :=
  (∃ i, i ≠ .point ∧ (BlsG2MulNegX.ARM64.sourceAt (target base .signed) 0 i).Contains p) ∨
  BlsPsi.ARM64.constantMember (target base .psi) p ∨
  BlsPsi2.ARM64.constantMember (target base .psi2) p ∨
  (fpModulus (target base .neg)).Contains p ∨
  BlsG2Add.ARM64.constantsAt (target base .add) p ∨
  (oneRegion (target base .add)).Contains p

structure Tables (base : Word) (m : Arm64.Memory) : Prop where
  signed : SignedTables (target base .signed) m
  psi : PsiTables (target base .psi) m
  psi2 : Psi2Tables (target base .psi2) m
  add : AddTables (target base .add) m
  negValid : (fpModulus (target base .neg)).Valid
  neg : readWords m (fpModulus (target base .neg)).base = modulusWords

/-- A condition only on the linked constant bytes. The rest of memory is unrestricted. -/
def LinkedTables (base : Word) (m : Arm64.Memory) : Prop :=
  ∀ u : Arm64.Memory, (∀ p, constants base p → u.read8 p = m.read8 p) → Tables base u

theorem LinkedTables.change {base : Word} {m u : Arm64.Memory} (h : LinkedTables base m)
    (same : ∀ p, constants base p → u.read8 p = m.read8 p) : LinkedTables base u :=
  fun v hv => h v (fun p hp => (hv p hp).trans (same p hp))

end Crypto.BlsClearCofactor.ARM64
