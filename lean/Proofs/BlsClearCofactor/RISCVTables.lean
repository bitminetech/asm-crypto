import Proofs.BlsClearCofactor.RISCVPhysical
import Proofs.BlsG2MulNegX.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (blsX)
open Crypto.BlsG2Mul.Standard.RISCV64 (InfinityModelLoaded)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  ∃ i, i ≠ Input.point ∧ (source cpu i).Contains p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ i, (extent cpu i).Contains p) ∨ cofactorPools base cpu p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  padding : Padding cpu cpu
  codeValid : ∀ r, (extent cpu r).Valid
  parameterAligned : (parameter cpu).toNat % 8 = 0
  negBaseAligned : (negBase cpu.pc).toNat % 8 = 0
  infinityAligned : (infinityRegion cpu).base.toNat % 8 = 0
  oneAligned : (oneRegion cpu).base.toNat % 8 = 0
  negPoolAligned : (negPool cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion cpu).base.toNat % 8 = 0
  arithmeticAligned : ∀ op, (arithmeticPool cpu op).base.toNat % 8 = 0
  parameterMatches : (Crypto.P256.ModAdd.RISCV64.readLimbs cpu.mem (parameter cpu)).value = blsX
  negModulus : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (negPool cpu).base = modulusWords
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  literal : InfinityModelLoaded cpu.mem (infinityRegion cpu).base
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  constantsValid : ∀ i, i ≠ Input.point → (source cpu i).Valid

end Crypto.BlsG2MulNegX.RISCV64

namespace Crypto.BlsPsi.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsPsi2 (readCoordinate montgomeryOne)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  constantMember base cpu p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  mapped : Mapped base cpu cpu
  multipliersInput : Window (multipliersArea base)
  oneInput : Window (oneArea base)
  xMultiplierValue : readCoordinate cpu.mem (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate cpu.mem ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolWindow : ∀ op, Window (mulPool base cpu op)
  mulModulus : ∀ op, readLimbs cpu.mem (mulPool base cpu op).base = modulusWords
  mulInverse : cpu.mem.read64 ((mulPool base cpu .multiply).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolWindow : Window (negatePool base)
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu))
  affinePool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu))
  affineOne : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu))
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolWindow : ∀ op, Window (affineMultiplyPool base cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (affineSquarePool base cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

end Crypto.BlsPsi.RISCV64

namespace Crypto.BlsPsi2.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64 (Window)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  constantMember base cpu p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  codeMember base cpu p ∨ constantMember base cpu p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  mapped : Mapped base cpu cpu
  scalarInput : Window (scalarArea base)
  oneInput : Window (oneArea base)
  scalarValue : (readLimbs cpu.mem (scalarArea base).base).value = scalar
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  scalePoolWindow : Window (scalePool base cpu)
  scaleModulus : readLimbs cpu.mem (scalePool base cpu).base = modulusWords
  scaleInverse : cpu.mem.read64 ((scalePool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolWindow : Window (negatePool base cpu)
  negateModulus : readLimbs cpu.mem (negatePool base cpu).base = modulusWords
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu))
  affinePool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu))
  affineOne : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu))
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolWindow : ∀ op, Window (affineMultiplyPool base cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (affineSquarePool base cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

end Crypto.BlsPsi2.RISCV64

namespace Crypto.BlsG2Add.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ op, (arithmeticPool cpu op).Contains p) ∨ (poolRegion cpu).Contains p ∨ (oneRegion cpu).Contains p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ i, (extent cpu i).Contains p) ∨ cofactorPools base cpu p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  poolValid : (poolRegion cpu).Valid
  poolAligned : (poolRegion cpu).base.toNat % 8 = 0
  arithmeticAligned : ∀ op, (arithmeticPool cpu op).base.toNat % 8 = 0
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  codeValid : ∀ r, (extent cpu r).Valid
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec
  oneValid : (oneRegion cpu).Valid
  oneAligned : (oneRegion cpu).base.toNat % 8 = 0
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384%modulus

end Crypto.BlsG2Add.RISCV64

namespace Crypto.BlsG2Double.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ op, (arithmeticPool cpu op).Contains p) ∨ (poolRegion cpu).Contains p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ i, (extent cpu i).Contains p) ∨ cofactorPools base cpu p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  poolValid : (poolRegion cpu).Valid
  poolAligned : (poolRegion cpu).base.toNat % 8 = 0
  arithmeticAligned : ∀ op, (arithmeticPool cpu op).base.toNat % 8 = 0
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  codeValid : ∀ r, (extent cpu r).Valid
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

end Crypto.BlsG2Double.RISCV64

namespace Crypto.BlsG2Neg.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (loaded)

def cofactorPools (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (poolRegion base).Contains p

def cofactorStatic (base : Addr) (cpu : CPU) (p : Addr) : Prop :=
  (∃ i, (imageRegion base i).Contains p) ∨ (poolRegion base).Contains p

structure CofactorTables (base : Addr) (cpu : CPU) : Prop where
  nativeImage : ∀ image : Image, loaded image.bytes (image.address base) cpu
  baseAligned : base.toNat % 8 = 0
  imageExtent : ∀ image, (imageRegion base image).Valid
  poolExtent : (poolRegion base).Valid
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  nativeExecutable : ∀ image : Image, cpu.mem.canExec (image.address base) (byteLength image.bytes + 2) = true

end Crypto.BlsG2Neg.RISCV64

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Addr)
def cofactorPools (base : Addr) (s : CPU) (p : Addr) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.cofactorPools base s p
  | .psi => BlsPsi.RISCV64.cofactorPools base s p
  | .psi2 => BlsPsi2.RISCV64.cofactorPools base s p
  | .add => BlsG2Add.RISCV64.cofactorPools base s p
  | .double => BlsG2Double.RISCV64.cofactorPools base s p
  | .neg => BlsG2Neg.RISCV64.cofactorPools base s p
end Crypto.BlsClearCofactor.RISCV64

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Addr)
def cofactorStatic (base : Addr) (s : CPU) (p : Addr) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.cofactorStatic base s p
  | .psi => BlsPsi.RISCV64.cofactorStatic base s p
  | .psi2 => BlsPsi2.RISCV64.cofactorStatic base s p
  | .add => BlsG2Add.RISCV64.cofactorStatic base s p
  | .double => BlsG2Double.RISCV64.cofactorStatic base s p
  | .neg => BlsG2Neg.RISCV64.cofactorStatic base s p
end Crypto.BlsClearCofactor.RISCV64

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Addr)
def Tables (base : Addr) (s : CPU) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.CofactorTables base s
  | .psi => BlsPsi.RISCV64.CofactorTables base s
  | .psi2 => BlsPsi2.RISCV64.CofactorTables base s
  | .add => BlsG2Add.RISCV64.CofactorTables base s
  | .double => BlsG2Double.RISCV64.CofactorTables base s
  | .neg => BlsG2Neg.RISCV64.CofactorTables base s
end Crypto.BlsClearCofactor.RISCV64
