import Proofs.Secp256k1Decompress.ARMLinked
import Proofs.Secp256k1Decompress.Arithmetic
import Proofs.Secp256k1LiftX.ARMInvocation
import Proofs.Secp256k1PointAffine.ARMInvocation

namespace Crypto.Secp256k1.Decompress.ARM64

open Crypto.Secp256k1.PointAdd (prime)
open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)

def inputBuffer (s : State) : Region := ⟨s.readReg64 .x0, 33⟩
def outputBuffer (s : State) : Region := ⟨s.readReg64 .x1, 64⟩
def stackBuffer (s : State) : Region := stackRegion s.sp 736
def modulusTable (base : BitVec 64) := LiftX.ARM64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.ARM64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.ARM64.exponentTable (liftBase base)
def affineModulusTable (base : BitVec 64) := PointAffine.ARM64.modulusTable (affineBase base)
def affineExponentTable (base : BitVec 64) := PointAffine.ARM64.exponentTable (affineBase base)

def nestedStack (s : State) : Region := regionSlice (stackBuffer s) 0 480
def localsArea (s : State) : Region := regionSlice (stackBuffer s) 480 160
def savedArea (s : State) : Region := regionSlice (stackBuffer s) 640 96
def projective (s : State) : Region := regionSlice (stackBuffer s) 480 96
def coordinatesArea (s : State) : Region := regionSlice (stackBuffer s) 576 64
def liftStack (s : State) : Region := regionSlice (stackBuffer s) 0 480
def affineStack (s : State) : Region := regionSlice (stackBuffer s) 144 336

structure Invocation (base : BitVec 64) (s : State) : Prop where
  start : s.pc = base
  aligned : base.toNat % 4 = 0
  live : s.status = .Running
  stackAvailable : 736 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  inputAlignment : (inputBuffer s).base.toNat % 8 = 0
  outputAlignment : (outputBuffer s).base.toNat % 8 = 0
  constantsAlignment : (modulusTable base).base.toNat % 8 = 0
  sevenAlignment : (sevenTable base).base.toNat % 8 = 0
  exponentAlignment : (exponentTable base).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exponent : Readable s.mem (exponentTable base)
  seven : Readable s.mem (sevenTable base)
  stackSeven : (stackBuffer s).Disjoint (sevenTable base)
  outputSeven : (outputBuffer s).Disjoint (sevenTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  outputTable : (outputBuffer s).Disjoint (modulusTable base)
  outputExponent : (outputBuffer s).Disjoint (exponentTable base)
  separated : (outputBuffer s).Disjoint (inputBuffer s)
  powerCodeValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (LiftX.ARM64.powerBase (liftBase base))).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (LiftX.ARM64.powerBase (liftBase base))).Valid
  stackPowerCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (LiftX.ARM64.powerBase (liftBase base)))
  stackMultiplyCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (LiftX.ARM64.powerBase (liftBase base)))
  loaded : ∀ routine, (imagesAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent
  affineConstantsAlignment : (affineModulusTable base).base.toNat % 8 = 0
  affineExponentAlignment : (affineExponentTable base).base.toNat % 8 = 0
  affineTable : Readable s.mem (affineModulusTable base)
  affineExponent : Readable s.mem (affineExponentTable base)
  affineStackTable : (stackBuffer s).Disjoint (affineModulusTable base)
  affineStackExponent : (stackBuffer s).Disjoint (affineExponentTable base)
  affineOutputTable : (outputBuffer s).Disjoint (affineModulusTable base)
  affineOutputExponent : (outputBuffer s).Disjoint (affineExponentTable base)
  affinePowerCodeValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase (affineBase base))).Valid
  affineMultiplyCodeValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase (affineBase base))).Valid
  affineStackPowerCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase (affineBase base)))
  affineStackMultiplyCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase (affineBase base)))
  affinePrimeWord : (readLimbs s.mem (affineModulusTable base).base).value = prime
  affineInverseWord : (s.mem.read64 ((affineModulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  affineOneWord : (readLimbs s.mem ((affineModulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  affineExponentWord : (readLimbs s.mem (affineExponentTable base).base).value = PointAffine.exponent

end Crypto.Secp256k1.Decompress.ARM64
