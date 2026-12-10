import Proofs.BlsG1Uncompress.ARMLinked
import Proofs.BlsFpNeg.ARM64Equal
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 600⟩
  | .fromBytes .parser => Crypto.BlsFpFromBytes.StandardARM64.codeRegion (fromBytesAt base)
  | .fromBytes .multiply => Crypto.BlsFpFromBytes.StandardARM64.multiplyRegion (fromBytesAt base)
  | .multiply => Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (mulAt base)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.imageRegion (addAt base)
  | .sqrt part => Crypto.BlsFpSqrt.ARM64.Standard.codeArea (sqrtAt base) part
  | .sign .wrapper => Crypto.BlsFpSignBit.ARM64.StandardCall.codeRegion (signAt base)
  | .sign .canonical => Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalRegion (signAt base)
  | .sign .multiply => Crypto.BlsFpSignBit.ARM64.StandardCall.multiplyRegion (signAt base)
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.imageRegion (negAt base)

inductive Literal where
  | one | four | parserRadix | parserModulus | parserCompare | multiplyModulus | addModulus
  | rootExponent | rootOne | rootModulus | signModulus | signChildModulus | negModulus

def literalArea (base : Address) : Literal → Region
  | .one => ⟨base + BitVec.ofNat 64 arm64OneDelta, 48⟩
  | .four => ⟨base + BitVec.ofNat 64 arm64FourDelta, 48⟩
  | .parserRadix => Crypto.BlsFpFromBytes.StandardARM64.radixRegion (fromBytesAt base)
  | .parserModulus => Crypto.BlsFpFromBytes.StandardARM64.constantsRegion (fromBytesAt base)
  | .parserCompare => Crypto.BlsFpFromBytes.StandardARM64.parserConstants (fromBytesAt base)
  | .multiplyModulus => Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (mulAt base)
  | .addModulus => Crypto.BlsFpAdd.ARM64.Standard.modulusRegion (addAt base)
  | .rootExponent => Crypto.BlsFpSqrt.ARM64.Standard.exponentArea (sqrtAt base)
  | .rootOne => Crypto.BlsFpSqrt.ARM64.Standard.oneArea (sqrtAt base)
  | .rootModulus => Crypto.BlsFpSqrt.ARM64.Standard.modulusArea (sqrtAt base)
  | .signModulus => Crypto.BlsFpSignBit.ARM64.StandardCall.constantsRegion (signAt base)
  | .signChildModulus => Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion (signAt base)
  | .negModulus => Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negAt base)

def input (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def output (s : State) : Region := ⟨s.readReg64 .x1, 144⟩
def frame (s : State) : Region := stackRegion s.sp 1440

def inputBytes (s : State) : Crypto.BlsFpNeg.FieldElement :=
  (readWords s.mem (input s).base).bytes

def scope (base : Address) (s : State) : BorrowScope where
  shared p := (input s).Contains p ∨ (∃ i, (codeArea base i).Contains p) ∨
    (∃ k, (literalArea base k).Contains p)
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

structure Constants (base : Address) (m : Arm64.Memory) : Prop where
  one : (readWords m (literalArea base .one).base).value = 2 ^ 384 % Crypto.BlsFpNeg.modulus
  four : (readWords m (literalArea base .four).base).value = 4 * 2 ^ 384 % Crypto.BlsFpNeg.modulus
  radix : (readWords m (literalArea base .parserRadix).base).value = Crypto.BlsFpFromBytes.radixSquared
  directModulus : ∀ kind ∈ [Literal.parserModulus, .parserCompare, .multiplyModulus, .addModulus,
      .rootModulus, .signModulus, .signChildModulus, .negModulus], readWords m (literalArea base kind).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : ∀ kind ∈ [Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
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
  stackAvailable : 1440 ≤ cpu.sp.toNat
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

def xArea (s : State) := regionSlice (frame s) 1136 48
def yArea (s : State) := regionSlice (frame s) 1184 48
def zArea (s : State) := regionSlice (frame s) 1232 48
def rhsArea (s : State) := regionSlice (frame s) 1280 48
def signArea (s : State) := regionSlice (frame s) 1328 8
def saveArea (s : State) := regionSlice (frame s) 1344 96

end Crypto.BlsG1Uncompress.ARM64
