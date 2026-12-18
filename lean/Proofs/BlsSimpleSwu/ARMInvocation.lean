import Proofs.BlsSimpleSwu.Plan
import Proofs.BlsSwuG.ARMInvocation
import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp2SquareStandard.ARMInvocation
import Proofs.BlsFp2AddStandard.ARMResources
import Proofs.BlsFp2Sqrt.ARMInvocation
import Proofs.BlsFp2Sgn0.ARMResources
import Proofs.BlsSimpleSwu.ARMLinked
import Proofs.BlsFpNeg.ARM64Equal
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 684⟩
  | .inverse i => BlsFp2Inverse.ARM64.codeArea (inverseAt base) i
  | .scalar => BlsFpAdd.ARM64.imageRegion (scalarAt base)
  | .curve i => BlsSwuG.ARM64.codeArea (curveAt base) i
  | .square i => BlsFp2SquareStandard.ARM64.imageRegion (squareAt base) i
  | .multiply => BlsFp2MulStandard.ARM64.codeRegion (mulAt base)
  | .add .wrapper => BlsFp2AddStandard.ARM64.wrapperRegion (addAt base)
  | .add .scalar => BlsFp2AddStandard.ARM64.scalarRegion (addAt base)
  | .sqrt i => BlsFp2Sqrt.ARM64.codeArea (sqrtAt base) i
  | .sign .wrapper => BlsFp2Sgn0.ARM64.codeRegion (signAt base)
  | .sign (.canonical .canonical) => BlsFp2Sgn0.ARM64.canonicalCode (signAt base)
  | .sign (.canonical .multiply) => BlsFp2Sgn0.ARM64.multiplyCode (signAt base)
  | .negate => BlsFp2NegStandard.ARM64.imageRegion (negAt base)

inductive Literal where
  | one | table | scalarModulus
  | invExponent | invOne | invModulus | invAdd | invNeg
  | curveModulus | curveSquared | curveAdd
  | square (op : BlsFp2SquareStandard.Operation)
  | multiplyModulus | modulusSquared | addModulus
  | rootExponent | rootHalf | rootInverseExponent | rootOne | rootDirect | rootModulus
  | signModulus | negModulus

def literalArea (base : Address) : Literal → Region
  | .one => ⟨base + BitVec.ofNat 64 arm64OneDelta, 48⟩
  | .table => ⟨base + BitVec.ofNat 64 arm64TableDelta, 288⟩
  | .scalarModulus => BlsFpAdd.ARM64.modulusRegion (scalarAt base)
  | .invExponent => BlsFpInverse.ARM64.Standard.exponentArea (BlsFp2Inverse.ARM64.inverseAt (inverseAt base))
  | .invOne => BlsFpInverse.ARM64.Standard.oneArea (BlsFp2Inverse.ARM64.inverseAt (inverseAt base))
  | .invModulus => BlsFpInverse.ARM64.Standard.modulusArea (BlsFp2Inverse.ARM64.inverseAt (inverseAt base))
  | .invAdd => BlsFp2Inverse.ARM64.addConstants (inverseAt base)
  | .invNeg => BlsFp2Inverse.ARM64.negateConstants (inverseAt base)
  | .curveModulus => BlsSwuG.ARM64.constantPool (curveAt base)
  | .curveSquared => BlsSwuG.ARM64.mulConstants (curveAt base)
  | .curveAdd => BlsSwuG.ARM64.scalarPool (curveAt base) .add
  | .square op => BlsFp2SquareStandard.ARM64.constants (squareAt base) op
  | .multiplyModulus => BlsFp2MulStandard.ARM64.constants (mulAt base)
  | .modulusSquared => BlsFp2MulStandard.ARM64.squared (mulAt base)
  | .addModulus => BlsFp2AddStandard.ARM64.pool (addAt base)
  | .rootExponent => BlsFp2Sqrt.ARM64.exponentArea (sqrtAt base)
  | .rootHalf => BlsFp2Sqrt.ARM64.halfArea (sqrtAt base)
  | .rootInverseExponent => BlsFp2Sqrt.ARM64.inverseExponent (sqrtAt base)
  | .rootOne => BlsFp2Sqrt.ARM64.oneArea (sqrtAt base)
  | .rootDirect => BlsFp2Sqrt.ARM64.directPool (sqrtAt base)
  | .rootModulus => BlsFp2Sqrt.ARM64.modulusArea (sqrtAt base)
  | .signModulus => BlsFp2Sgn0.ARM64.constantPool (signAt base)
  | .negModulus => BlsFp2NegStandard.ARM64.modulusRegion (negAt base)

def input (s : State) : Region := ⟨s.readReg64 .x1, 96⟩
def output (s : State) : Region := ⟨s.readReg64 .x0, 192⟩

/-- The largest callee reservation is SWU-G's 1456-byte frame. -/
def frame (s : State) : Region := stackRegion s.sp 2432

def readPair (m : Arm64.Memory) (p : Address) : Value := (BlsFp6Neg.readFp2 m p).values
def parameter (s : State) := readPair s.mem (input s).base

open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)
open BlsFp6Mul (fromFp2 reduced)

def scope (base : Address) (s : State) : BorrowScope where
  shared p := (input s).Contains p ∨ (∃ i, (codeArea base i).Contains p) ∨
    (∃ k, (literalArea base k).Contains p)
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

structure Constants (base : Address) (m : Arm64.Memory) : Prop where
  one : (readWords m (literalArea base .one).base).value = 2 ^ 384 % Crypto.BlsFpNeg.modulus
  coeffA : readPair m (literalArea base .table).base = fromFp2 Aprime
  coeffB : readPair m ((literalArea base .table).base + 96) = fromFp2 Bprime
  coeffZ : readPair m ((literalArea base .table).base + 192) = fromFp2 Z
  curveSquared : Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (literalArea base .curveSquared).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModulus : ∀ op, readWords m (literalArea base (.square op)).base = BlsFpNeg.modulusWords
  squared : Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (literalArea base .modulusSquared).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  half : (readWords m (literalArea base .rootHalf).base).value =
    BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inverseExponent : (readWords m (literalArea base .rootInverseExponent).base).value = BlsFpNeg.modulus - 2
  invExponent : (readWords m (literalArea base .invExponent).base).value = BlsFpNeg.modulus - 2
  invOne : (readWords m (literalArea base .invOne).base).value = BlsFpPow.montgomeryOne
  directModulus : ∀ kind ∈ [Literal.scalarModulus, .multiplyModulus, .addModulus, .invModulus, .invAdd,
      .invNeg, .curveModulus, .curveAdd, .rootDirect, .rootModulus, .signModulus, .negModulus],
    readWords m (literalArea base kind).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : ∀ kind ∈ [Literal.invModulus, .square .multiply, .multiplyModulus, .rootModulus,
      .signModulus, .curveModulus],
    m.read64 ((literalArea base kind).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponent : (readWords m (literalArea base .rootExponent).base).value = Crypto.BlsFpSqrt.exponent
  rootOne : (readWords m (literalArea base .rootOne).base).value = Crypto.BlsFpPow.montgomeryOne

structure Invocation (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 8 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 2432 ≤ cpu.sp.toNat
  canonical : reduced (parameter cpu)
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ k, (literalArea base k).Valid
  alignedLiteral : ∀ k, (literalArea base k).base.toNat % 8 = 0
  stackOutput : (frame cpu).Disjoint (output cpu)
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea base k).Contains p → cpu.mem.canRead p 1 = true
  constants : Constants base cpu.mem
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure SamePublic (a b : State) : Prop where
  stack : a.sp = b.sp
  inputAddress : (input a).base = (input b).base
  outputAddress : (output a).base = (output b).base
  returnAddress : a.readReg64 .lr = b.readReg64 .lr
  field : parameter a = parameter b

def workArea (s : State) := regionSlice (frame s) 1456 880
def saveArea (s : State) := regionSlice (frame s) 2336 96

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem table_base (base : Address) :
    curveAt base + BitVec.ofInt 64 BlsSwuG.arm64CurveDelta = (literalArea base .table).base := by
  unfold curveAt
  rw [BitVec.add_assoc]
  rfl

#print axioms frame_valid
#print axioms table_base

end Crypto.BlsSimpleSwu.ARM64
