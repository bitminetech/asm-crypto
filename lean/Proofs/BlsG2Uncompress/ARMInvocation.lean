import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.BlsG2Uncompress.PointMemory
import Proofs.BlsFp2SquareStandard.ARMInvocation
import Proofs.BlsFp2AddStandard.ARMResources
import Proofs.BlsFp2Sqrt.ARMInvocation
import Proofs.BlsFp2SignBit.ARMStandardResources
import Proofs.BlsG2Uncompress.ARMLinked
import Proofs.BlsFpNeg.ARM64Equal
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 0x314⟩
  | .fromBytes .parser => Crypto.BlsFpFromBytes.StandardARM64.codeRegion (fromBytesAt base)
  | .fromBytes .multiply => Crypto.BlsFpFromBytes.StandardARM64.multiplyRegion (fromBytesAt base)
  | .square i => BlsFp2SquareStandard.ARM64.imageRegion (squareAt base) i
  | .multiply => BlsFp2MulStandard.ARM64.codeRegion (mulAt base)
  | .add .wrapper => BlsFp2AddStandard.ARM64.wrapperRegion (addAt base)
  | .add .scalar => BlsFp2AddStandard.ARM64.scalarRegion (addAt base)
  | .sqrt i => BlsFp2Sqrt.ARM64.codeArea (sqrtAt base) i
  | .sign .wrapper => BlsFp2SignBit.ARM64.StandardCall.codeRegion (signAt base)
  | .sign (.sign .wrapper) => BlsFpSignBit.ARM64.StandardCall.codeRegion
      (BlsFp2SignBit.ARM64.StandardCall.signBase (signAt base))
  | .sign (.sign .canonical) => BlsFpSignBit.ARM64.StandardCall.canonicalRegion
      (BlsFp2SignBit.ARM64.StandardCall.signBase (signAt base))
  | .sign (.sign .multiply) => BlsFpSignBit.ARM64.StandardCall.multiplyRegion
      (BlsFp2SignBit.ARM64.StandardCall.signBase (signAt base))
  | .negate => BlsFp2NegStandard.ARM64.imageRegion (negAt base)

inductive Literal where
  | one | twist | parserRadix | parserModulus | parserCompare
  | square (op : BlsFp2SquareStandard.Operation)
  | multiplyModulus | modulusSquared | addModulus
  | rootExponent | rootHalf | rootInverseExponent | rootOne | rootDirect | rootModulus
  | signModulus | signChildModulus | negModulus

def literalArea (base : Address) : Literal → Region
  | .one => ⟨base + BitVec.ofNat 64 arm64OneDelta, 48⟩
  | .twist => ⟨base + BitVec.ofNat 64 arm64TwistDelta, 96⟩
  | .parserRadix => BlsFpFromBytes.StandardARM64.radixRegion (fromBytesAt base)
  | .parserModulus => BlsFpFromBytes.StandardARM64.constantsRegion (fromBytesAt base)
  | .parserCompare => BlsFpFromBytes.StandardARM64.parserConstants (fromBytesAt base)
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
  | .signModulus => BlsFp2SignBit.ARM64.StandardCall.constantPool (signAt base)
  | .signChildModulus => BlsFp2SignBit.ARM64.StandardCall.childPool (signAt base)
  | .negModulus => BlsFp2NegStandard.ARM64.modulusRegion (negAt base)

def input (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def output (s : State) : Region := ⟨s.readReg64 .x1, 288⟩
def frame (s : State) : Region := stackRegion s.sp 1824

def inputBytes (s : State) : Input := readMemoryBytes s.mem (input s).base

def scope (base : Address) (s : State) : BorrowScope where
  shared p := (input s).Contains p ∨ (∃ i, (codeArea base i).Contains p) ∨
    (∃ k, (literalArea base k).Contains p)
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

structure Constants (base : Address) (m : Arm64.Memory) : Prop where
  one : (readWords m (literalArea base .one).base).value = 2 ^ 384 % Crypto.BlsFpNeg.modulus
  twistValue : (BlsFp6Neg.readFp2 m (literalArea base .twist).base).bytes = twist
  squareModulus : ∀ op, readWords m (literalArea base (.square op)).base = BlsFpNeg.modulusWords
  squared : Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (literalArea base .modulusSquared).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  half : (readWords m (literalArea base .rootHalf).base).value =
    BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inverseExponent : (readWords m (literalArea base .rootInverseExponent).base).value = BlsFpNeg.modulus - 2
  radix : (readWords m (literalArea base .parserRadix).base).value = Crypto.BlsFpFromBytes.radixSquared
  directModulus : ∀ kind ∈ [Literal.parserModulus, .parserCompare, .multiplyModulus, .addModulus,
      .rootDirect, .rootModulus, .signModulus, .signChildModulus, .negModulus], readWords m (literalArea base kind).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : ∀ kind ∈ [Literal.parserModulus, .square .multiply, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
    m.read64 ((literalArea base kind).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponent : (readWords m (literalArea base .rootExponent).base).value = Crypto.BlsFpSqrt.exponent
  rootOne : (readWords m (literalArea base .rootOne).base).value = Crypto.BlsFpPow.montgomeryOne

structure Invocation (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1824 ≤ cpu.sp.toNat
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
  encoding : inputBytes a = inputBytes b

def workArea (s : State) := regionSlice (frame s) 1328 400
def xArea (s : State) := regionSlice (frame s) 1328 96
def yArea (s : State) := regionSlice (frame s) 1424 96
def zArea (s : State) := regionSlice (frame s) 1520 96
def rhsArea (s : State) := regionSlice (frame s) 1616 96
def signArea (s : State) := regionSlice (frame s) 1712 8
def saveArea (s : State) := regionSlice (frame s) 1728 96

theorem input_head (s : State) :
    (inputBytes s)[0] = UInt8.ofBitVec (s.mem.read8 (input s).base) := by
  simp [inputBytes, readMemoryBytes]

#print axioms input_head

end Crypto.BlsG2Uncompress.ARM64
