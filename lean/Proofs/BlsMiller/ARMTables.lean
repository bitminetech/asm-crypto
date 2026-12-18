import Proofs.BlsMiller.ARMLinked
import Proofs.BlsG2Add.ARMResources
import Proofs.BlsFp2MulFpStandard.ARMResources

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 4200000
namespace Crypto.BlsMiller.ARM64

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)

def constantPool (k : Bool) (base : Word) :=
  BlsFp2MulStandard.ARM64.constants (anchor k base .mul)

def squaredPool (k : Bool) (base : Word) :=
  BlsFp2MulStandard.ARM64.squared (anchor k base .mul)

def squarePool (k : Bool) (base : Word) :=
  BlsFp2SquareStandard.ARM64.constants (anchor k base .square)

def negPool (k : Bool) (base : Word) :=
  BlsFp2NegStandard.ARM64.modulusRegion (anchor k base .neg)

def oneRegion (base : Word) : Region :=
  ⟨base + BitVec.ofInt 64 BlsMillerAdd.Image.arm64OneDelta,48⟩

theorem add_table (base : Word) :
    BlsFp2AddStandard.ARM64.pool (anchor false base .add) = squarePool false base .add := by
  simp only [BlsFp2AddStandard.ARM64.pool,BlsFp2AddStandard.ARM64.scalarBase,squarePool,
    BlsFp2SquareStandard.ARM64.constants,BlsFpAdd.ARM64.Standard.modulusRegion,anchor,BitVec.add_assoc]
  rfl

theorem sub_table (k : Bool) (base : Word) :
    BlsFp2SubStandard.ARM64.pool (anchor k base .sub) = squarePool k base .subtract := by
  simp only [BlsFp2SubStandard.ARM64.pool,BlsFp2SubStandard.ARM64.scalarBase,squarePool,
    BlsFp2SquareStandard.ARM64.constants,BlsFpSub.ARM64.Standard.modulusRegion,anchor,BitVec.add_assoc]
  cases k <;> rfl

theorem scaleX_table (k : Bool) (base : Word) :
    BlsFp2MulFpStandard.ARM64.pool (anchor k base .scaleX) = squarePool k base .multiply := by
  simp only [BlsFp2MulFpStandard.ARM64.pool,BlsFp2MulFpStandard.ARM64.scalarBase,squarePool,
    BlsFp2SquareStandard.ARM64.constants,BlsFpMul.ARM64.StandardCall.modulusRegion,anchor,BitVec.add_assoc]
  cases k <;> rfl


theorem sum_mul (base : Word) :
    BlsG2Add.ARM64.constantPool (sumAnchor base) = constantPool true base ∧
    BlsG2Add.ARM64.squaredPool (sumAnchor base) = squaredPool true base := by
  simp only [BlsG2Add.ARM64.constantPool,BlsG2Add.ARM64.squaredPool,BlsG2Double.ARM64.constantPool,
    BlsG2Double.ARM64.squaredPool,BlsG2Add.ARM64.doubleBase,sumAnchor,constantPool,squaredPool,
    anchor,BitVec.add_assoc]
  exact ⟨rfl,rfl⟩

theorem sum_square (base : Word) (op : BlsFp2SquareStandard.Operation) :
    BlsG2Add.ARM64.squarePool (sumAnchor base) op = squarePool true base op := by
  simp only [BlsG2Add.ARM64.squarePool,BlsG2Double.ARM64.squarePool,BlsG2Double.ARM64.squareBase,
    BlsG2Add.ARM64.doubleBase,sumAnchor,squarePool,anchor,BitVec.add_assoc]
  rfl

theorem sum_one (base : Word) :
    BlsG2Add.ARM64.oneRegion (sumAnchor base) = oneRegion base := by
  simp only [BlsG2Add.ARM64.oneRegion,sumAnchor,oneRegion,BitVec.add_assoc]
  rfl

#print axioms add_table
#print axioms sub_table
#print axioms scaleX_table
#print axioms sum_mul
#print axioms sum_square
#print axioms sum_one

end Crypto.BlsMiller.ARM64
