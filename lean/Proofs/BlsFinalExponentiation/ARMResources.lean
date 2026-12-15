import Proofs.BlsFinalExponentiation.ARMPair
import Proofs.BlsFinalExponentiation.Capacity

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (whole)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp6Neg (readFp2)
open Arm64 (State)

def tableBase (base : Word) := base + BitVec.ofInt 64 arm64ExponentDelta

inductive Constant (base p : Word) : Prop where
  | exponent (hit : (Region.mk (tableBase base) 24).Contains p)
  | inverse (hit : BlsFp12Inverse.ARM64.constantMember (inverseBase base) p)
  | multiply (hit : BlsFp12MulStandard.ARM64.constantMember (multiplyBase base) p)
  | conjugate (hit : (BlsFp12Conjugate.ARM64.modulusRegion (conjugateBase base)).Contains p)
  | frobenius (i : BlsFp12Frobenius.ARM64.Table) (hit : (i.region (frobeniusBase base)).Contains p)
  | power (i : BlsFp12CyclotomicPow.ARM64.Constant)
      (hit : (BlsFp12CyclotomicPow.ARM64.constantRegion (powerBase base) i).Contains p)

section
open Crypto.BlsFp12Frobenius Crypto.BlsFp12Frobenius.ARM64

structure FrobeniusData (base : Word) (m : Arm64.Memory) : Prop where
  tableWords : ∀ i : Fin 6, readFp2 m (laneAddr (powers base).base i) = table i
  offsets : ∀ i : Fin 6, m.read16 (positionAddr base i) = BitVec.ofNat 16 (96 * i.val)
  degrees : ∀ i : Fin 6, m.read16 (positionAddr base i + 2#64) = BitVec.ofNat 16 (degree i).val
  negValue : pack (Crypto.BlsFp2Mul.ARM64.readWords m (negPool base).base 6) = BlsFpNeg.modulus
  modulusValue : pack (Crypto.BlsFp2Mul.ARM64.readWords m (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : m.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (Crypto.BlsFp2Mul.ARM64.readWords m (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus

end

section
open Crypto.BlsFp12CyclotomicPow Crypto.BlsFp12CyclotomicPow.ARM64

structure PowerData (base : Word) (m : Arm64.Memory) : Prop where
  scalarMatch : ∀ i, BlsFpNeg.ARM64.readWords m (constantRegion base (.scalar i)).base = BlsFpNeg.modulusWords
  productMatch : ∀ i, BlsFpNeg.ARM64.readWords m (constantRegion base (.product i)).base = BlsFpNeg.modulusWords
  squareMatch : BlsFpNeg.ARM64.readWords m (constantRegion base .squareModulus).base = BlsFpNeg.modulusWords
  oneValue : pack (readWords m (constantRegion base .one) 6) = 2^384 % BlsFpNeg.modulus
  modulusValue : ∀ i : Bool, let r := constantRegion base (if i then .squareModulus else .multiplyModulus)
    pack (readWords m r 6) = BlsFpNeg.modulus ∧
    m.read64 (r.base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse ∧
    r.base.toNat % 8 = 0
  squaresValue : ∀ i : Bool, let r := constantRegion base (if i then .squareSquared else .multiplySquared)
    pack (readWords m r 12) = BlsFpNeg.modulus * BlsFpNeg.modulus

end

structure TableData (base : Word) (m : Arm64.Memory) : Prop where
  exponents : ∀ e : Exponent, m.read64 (tableBase base + BitVec.ofNat 64 e.offset) = BitVec.ofNat 64 e.value
  inv : BlsFp12Inverse.ARM64.ConstantValues (inverseBase base) m
  mul : BlsFp12MulStandard.ARM64.ConstantValues (multiplyBase base) m
  conjugate : BlsFpNeg.ARM64.readWords m (BlsFp12Conjugate.ARM64.modulusRegion (conjugateBase base)).base =
    BlsFpNeg.modulusWords
  frobenius : FrobeniusData (frobeniusBase base) m
  power : PowerData (powerBase base) m

structure Placement (base : Word) : Prop where
  aligned : base.toNat % 8 = 0
  code : ∀ i, (imageRegion base i).Valid
  exponents : (Region.mk (tableBase base) 24).Valid
  expAligned : (tableBase base).toNat % 8 = 0
  conj : (BlsFp12Conjugate.ARM64.modulusRegion (conjugateBase base)).Valid
  conjAligned : (BlsFp12Conjugate.ARM64.modulusRegion (conjugateBase base)).base.toNat % 8 = 0
  invAlignedBase : (inverseBase base).toNat % 8 = 0
  invValidPool : ∀ op, (BlsFp12Inverse.ARM64.pool (inverseBase base) op).Valid
  invAlignedPool : ∀ op, (BlsFp12Inverse.ARM64.pool (inverseBase base) op).base.toNat % 8 = 0
  invValidConstants : (BlsFp12Inverse.ARM64.constants (inverseBase base)).Valid
  invAlignedConstants : (BlsFp12Inverse.ARM64.constants (inverseBase base)).base.toNat % 8 = 0
  invValidSquare : (BlsFp12Inverse.ARM64.squared (inverseBase base)).Valid
  invValidInverseSquare : (BlsFp6Inverse.ARM64.mulConstants (BlsFp12Inverse.ARM64.inverseBase (inverseBase base))).Valid
  invValidExponent : (BlsFpInverse.ARM64.Standard.exponentArea (BlsFp12Inverse.ARM64.fpInverseBase (inverseBase base))).Valid
  invAlignedExponent : (BlsFpInverse.ARM64.Standard.exponentArea (BlsFp12Inverse.ARM64.fpInverseBase (inverseBase base))).base.toNat % 8 = 0
  invValidOne : (BlsFpInverse.ARM64.Standard.oneArea (BlsFp12Inverse.ARM64.fpInverseBase (inverseBase base))).Valid
  invValidModulus : (BlsFpInverse.ARM64.Standard.modulusArea (BlsFp12Inverse.ARM64.fpInverseBase (inverseBase base))).Valid
  mulAlignedBase : (multiplyBase base).toNat % 8 = 0
  mulValidPool : ∀ op, (BlsFp12MulStandard.ARM64.pool (multiplyBase base) op).Valid
  mulAlignedPool : ∀ op, (BlsFp12MulStandard.ARM64.pool (multiplyBase base) op).base.toNat % 8 = 0
  mulValidConstants : (BlsFp12MulStandard.ARM64.constants (multiplyBase base)).Valid
  mulAlignedConstants : (BlsFp12MulStandard.ARM64.constants (multiplyBase base)).base.toNat % 8 = 0
  mulValidSquare : (BlsFp12MulStandard.ARM64.squared (multiplyBase base)).Valid
  frobTable : ∀ i : BlsFp12Frobenius.ARM64.Table, (i.region (frobeniusBase base)).Valid
  powersAligned : (BlsFp12Frobenius.ARM64.powers (frobeniusBase base)).base.toNat % 8 = 0
  constantsAligned : (BlsFp12Frobenius.ARM64.constants (frobeniusBase base)).base.toNat % 8 = 0
  powerTable : ∀ i, (BlsFp12CyclotomicPow.ARM64.constantRegion (powerBase base) i).Valid
  scalarAligned : ∀ i, (BlsFp12CyclotomicPow.ARM64.constantRegion (powerBase base) (.scalar i)).base.toNat % 8 = 0
  productAligned : ∀ i, (BlsFp12CyclotomicPow.ARM64.constantRegion (powerBase base) (.product i)).base.toNat % 8 = 0

structure Resources (base : Word) (l : Layout) (s : State) : Prop where
  placement : Placement base
  valid : l.Valid
  table : l.table = tableBase base
  aligned : ∀ i : Slot, (i.address l).toNat % 8 = 0
  loaded : ∀ i, (Image.program base i).CodeLoaded s.mem
  data : TableData base s.mem
  tables : ∀ p, Constant base p → s.mem.canRead p 1 = true
  inputs : ∀ (i : Slot) p, (i.region l).Contains p → s.mem.canRead p 1 = true
  area : ∀ p, l.child.Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (l.child.Contains p ∨ ∃ i : Slot, i ≠ .input ∧ (i.region l).Contains p) →
    s.mem.canWrite p 1 = true ∧ ¬Constant base p ∧ ∀ i, ¬(imageRegion base i).Contains p

structure Launch (base : Word) (l : Layout) (st : Stage) (s : State) : Prop extends AtCall base l st s where
  storage : Resources base l s
  inputs : st.site.Inputs l s.mem
  alignedSP : s.spAligned = true
  available : 3664 ≤ s.sp.toNat
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0

end Crypto.BlsFinalExponentiation.ARM64
