import Proofs.BlsG2InSubgroup.X86Outcome

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG2MulNegX.X86_64
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsG2MulNegXImage
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open EthLib.Cryptography.Bls (blsX)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  (∃ i, (imageRegion cpu i).Contains p) ∨ ∃ i, i ≠ Input.point ∧ i ≠ Input.link ∧ (source base cpu i).Contains p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  code : ∀ r : FullImage, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : FullImage, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  alignedParameter : (parameter base).toNat % 8 = 0
  parameterMatches : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView cpu.mem) (parameter base)).value = blsX
  negModulus : Crypto.BlsFpNeg.X86_64.memoryWords cpu (negPool base).base = modulusWords
  mulTarget : canonical (mulBase base) = true
  negTarget : canonical (negBase base) = true
  mulReturn : canonical (base+35#64) = true
  negReturn : canonical (base+46#64) = true
  doubleCanonical : canonical (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) = true
  addCanonical : canonical (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) = true
  afterDouble : canonical (mulBase base+344#64) = true
  afterAdd : canonical (mulBase base+745#64) = true
  afterFinal : canonical (mulBase base+1085#64) = true
  addCallee : ∀ stage ∈ BlsG2Add.projections ++ BlsG2Add.generic,
    canonical (BlsG2Add.X86_64.calleeAddress (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) stage) = true
  addDoubleReturn : canonical (BlsG2Mul.Standard.X86_64.addBase (mulBase base)+1260#64) = true
  addResume : ∀ offset ∈ BlsG2Add.x86Calls, canonical (BlsG2Add.X86_64.resume (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) offset) = true
  doubleCallee : ∀ stage ∈ BlsG2Double.stages,
    canonical (BlsG2Double.X86_64.calleeAddress (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) stage) = true
  doubleResume : ∀ offset ∈ BlsG2Double.X86_64.selectedCalls,
    canonical (BlsG2Double.X86_64.resume (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) offset) = true
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384%modulus
  constantsValid : ∀ i, i ≠ Input.point → i ≠ Input.link → (source base cpu i).Valid
  poolRead : ∀ i, i ≠ Input.point → i ≠ Input.link → CanRead (source base cpu i) authority

end Crypto.BlsG2MulNegX.X86_64

namespace Crypto.BlsPsi.X86_64
local instance subgroupFeatureProfile : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
open X86 Crypto.Baseline
open Crypto.BlsPsi2 (stateArea readCoordinate montgomeryOne)
open Crypto.X86_64 (byteView)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  executeCode : ∀ (i : Image) (j : Nat), j < byteLength i.bytes →
    canonical (i.address cpu base + BitVec.ofNat 64 j) = true ∧
      authority.executable (i.address cpu base + BitVec.ofNat 64 j)
  valid : ∀ i : Image, (i.extent cpu base).Valid
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  multipliersValid : (multipliersArea base).Valid
  multipliersAligned : (multipliersArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  xMultiplierValue : readCoordinate (byteView cpu.mem) (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate (byteView cpu.mem) ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolValid : ∀ op, (mulPool base cpu op).Valid
  mulModulus : ∀ op, readLimbs cpu.mem (mulPool base cpu op).base = modulusWords
  mulInverse : cpu.mem.readSize .q ((mulPool base cpu .multiply).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base).Valid
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsPsi.X86_64

namespace Crypto.BlsPsi.X86_64.ADX
local instance subgroupFeatureProfile : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
open X86 Crypto.Baseline
open Crypto.BlsPsi2 (stateArea readCoordinate montgomeryOne)
open Crypto.X86_64 (byteView)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  executeCode : ∀ (i : Image) (j : Nat), j < byteLength i.bytes →
    canonical (i.address cpu base + BitVec.ofNat 64 j) = true ∧
      authority.executable (i.address cpu base + BitVec.ofNat 64 j)
  valid : ∀ i : Image, (i.extent cpu base).Valid
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  multipliersValid : (multipliersArea base).Valid
  multipliersAligned : (multipliersArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  xMultiplierValue : readCoordinate (byteView cpu.mem) (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate (byteView cpu.mem) ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolValid : ∀ op, (mulPool base cpu op).Valid
  mulModulus : ∀ op, readLimbs cpu.mem (mulPool base cpu op).base = modulusWords
  mulInverse : cpu.mem.readSize .q ((mulPool base cpu .multiply).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base).Valid
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea true (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea true (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool true (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool true (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool true (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool true (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsPsi.X86_64.ADX

namespace Crypto.BlsPsi2.X86_64
local instance subgroupFeatureProfile : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  executeCode : ∀ (i : Image) (j : Nat), j < byteLength i.bytes →
    canonical (i.address cpu base + BitVec.ofNat 64 j) = true ∧
      authority.executable (i.address cpu base + BitVec.ofNat 64 j)
  valid : ∀ i : Image, (i.extent cpu base).Valid
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  scalarValid : (scalarArea base).Valid
  scalarAligned : (scalarArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  scalarValue : (readLimbs cpu.mem (scalarArea base).base).value = scalar
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  scalePoolAligned : (scalePool base cpu).base.toNat % 8 = 0
  scalePoolValid : (scalePool base cpu).Valid
  scaleModulus : readLimbs cpu.mem (scalePool base cpu).base = modulusWords
  scaleInverse : cpu.mem.readSize .q ((scalePool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base cpu).Valid
  negateModulus : readLimbs cpu.mem (negatePool base cpu).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsPsi2.X86_64

namespace Crypto.BlsPsi2.X86_64.ADX
local instance subgroupFeatureProfile : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  executeCode : ∀ (i : Image) (j : Nat), j < byteLength i.bytes →
    canonical (i.address cpu base + BitVec.ofNat 64 j) = true ∧
      authority.executable (i.address cpu base + BitVec.ofNat 64 j)
  valid : ∀ i : Image, (i.extent cpu base).Valid
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  scalarValid : (scalarArea base).Valid
  scalarAligned : (scalarArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  scalarValue : (readLimbs cpu.mem (scalarArea base).base).value = scalar
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  scalePoolAligned : (scalePool base cpu).base.toNat % 8 = 0
  scalePoolValid : (scalePool base cpu).Valid
  scaleModulus : readLimbs cpu.mem (scalePool base cpu).base = modulusWords
  scaleInverse : cpu.mem.readSize .q ((scalePool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base cpu).Valid
  negateModulus : readLimbs cpu.mem (negatePool base cpu).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea true (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea true (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea true (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool true (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool true (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool true (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool true (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool true (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsPsi2.X86_64.ADX

namespace Crypto.BlsG2Add.X86_64
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  (∃ i, (imageRegion cpu i).Contains p) ∨ (∃ op, (arithmeticPool base op).Contains p) ∨ (poolRegion base).Contains p ∨ (oneRegion base).Contains p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  code : ∀ r : Image, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : Image, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  poolValid : (poolRegion base).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) authority
  readPool : CanRead (poolRegion base) authority
  calleeCanonical : ∀ stage ∈ projections ++ generic, canonical (calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ x86Calls, canonical (resume base offset) = true
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) authority
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384%modulus

end Crypto.BlsG2Add.X86_64

namespace Crypto.BlsG2Double.X86_64
variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul.X86_64 (Subset)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  (∃ i, (imageRegion cpu i).Contains p) ∨ (∃ op, (arithmeticPool base op).Contains p) ∨ (poolRegion base).Contains p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  code : ∀ r : Image, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : Image, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  poolValid : (poolRegion base).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) authority
  readPool : CanRead (poolRegion base) authority
  calleeCanonical : ∀ stage ∈ stages, canonical (calleeAddress base stage) = true
  resumeCanonical : ∀ offset ∈ selectedCalls, canonical (resume base offset) = true
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG2Double.X86_64

namespace Crypto.BlsG2Neg.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def subgroupStatic (base : Val) (cpu : Cpu) (p : Val) : Prop :=
  (∃ i, (codeRegion base i).Contains p) ∨ (fpModulus base).Contains p

structure SubgroupTables (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loadedImage : ∀ r : Image, loaded r.bytes (r.address base) cpu
  codeExtent : ∀ r, (codeRegion base r).Valid
  fpModulusExtent : (fpModulus base).Valid
  constants : Crypto.BlsFpNeg.X86_64.memoryWords cpu (fpModulus base).base = Crypto.BlsFpNeg.modulusWords
  callerCode : ∀ p, (∃ r, (codeRegion base r).Contains p) → canonical p = true ∧ authority.executable p
  poolRead : ∀ p, (fpModulus base).Contains p → canonical p = true ∧ authority.readable p

end Crypto.BlsG2Neg.X86_64

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

def subgroupStatic (base : Val) (s : Cpu) (p : Val) : Callee → Prop
  | .signed => Crypto.BlsG2MulNegX.X86_64.subgroupStatic base s p
  | .psi => if hasADX then Crypto.BlsPsi.X86_64.ADX.subgroupStatic base s p else Crypto.BlsPsi.X86_64.subgroupStatic base s p
  | .psi2 => if hasADX then Crypto.BlsPsi2.X86_64.ADX.subgroupStatic base s p else Crypto.BlsPsi2.X86_64.subgroupStatic base s p
  | .add => Crypto.BlsG2Add.X86_64.subgroupStatic base s p
  | .double => Crypto.BlsG2Double.X86_64.subgroupStatic base s p
  | .neg => Crypto.BlsG2Neg.X86_64.subgroupStatic base s p

def Tables (base : Val) (s : Cpu) (a : Authority) : Callee → Prop
  | .signed => Crypto.BlsG2MulNegX.X86_64.SubgroupTables base s a
  | .psi => if hasADX then Crypto.BlsPsi.X86_64.ADX.SubgroupTables base s a else Crypto.BlsPsi.X86_64.SubgroupTables base s a
  | .psi2 => if hasADX then Crypto.BlsPsi2.X86_64.ADX.SubgroupTables base s a else Crypto.BlsPsi2.X86_64.SubgroupTables base s a
  | .add => Crypto.BlsG2Add.X86_64.SubgroupTables base s a
  | .double => Crypto.BlsG2Double.X86_64.SubgroupTables base s a
  | .neg => Crypto.BlsG2Neg.X86_64.SubgroupTables base s a
end Crypto.BlsG2InSubgroup.X86_64
