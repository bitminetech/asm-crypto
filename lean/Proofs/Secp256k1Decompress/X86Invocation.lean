import Proofs.Secp256k1Decompress.X86Linked
import Proofs.Secp256k1Decompress.Arithmetic
import Proofs.Secp256k1LiftX.X86Invocation
import Proofs.Secp256k1PointAffine.X86Invocation

namespace Crypto.Secp256k1.Decompress.X86_64

open Crypto.Secp256k1.PointAdd (prime)
open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append push_grants storeImmediate store_immediate_effect)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def inputBuffer (s : Cpu) : Region := ⟨s.regs.get .rdi, 33⟩
def outputBuffer (s : Cpu) : Region := ⟨s.regs.get .rsi, 64⟩
def stackBuffer (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 688
def returnBuffer (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def modulusTable (base : BitVec 64) := LiftX.X86_64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.X86_64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.X86_64.exponentTable (liftBase base)
def affineModulusTable (base : BitVec 64) := PointAffine.X86_64.modulusTable (affineBase base)
def affineExponentTable (base : BitVec 64) := PointAffine.X86_64.exponentTable (affineBase base)

def nestedStack (s : Cpu) : Region := regionSlice (stackBuffer s) 0 472
def localsArea (s : Cpu) : Region := regionSlice (stackBuffer s) 472 160
def savedArea (s : Cpu) : Region := regionSlice (stackBuffer s) 640 48
def projective (s : Cpu) : Region := regionSlice (stackBuffer s) 472 96
def coordinatesArea (s : Cpu) : Region := regionSlice (stackBuffer s) 568 64
def liftStack (s : Cpu) : Region := regionSlice (stackBuffer s) 0 464
def affineStack (s : Cpu) : Region := regionSlice (stackBuffer s) 128 336
def returnSlot (s : Cpu) : Region := regionSlice (stackBuffer s) 464 8

structure Invocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackAvailable : 688 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (s.mem.readSize .q (returnBuffer s).base) = true
  liftCanonical : X86.canonical (liftBase base) = true
  affineCanonical : X86.canonical (affineBase base) = true
  liftLink : X86.canonical (base + 34#64) = true
  affineLink : X86.canonical (base + 56#64) = true
  powerCanonical : X86.canonical (LiftX.X86_64.powerBase (liftBase base)) = true
  callReturn : ∀ i, X86.canonical (liftBase base + BitVec.ofNat 64 (LiftX.X86_64.linkOffset i)) = true
  callTarget : ∀ i, X86.canonical (liftBase base + BitVec.ofNat 64 (LiftX.X86_64.targetOffset i)) = true
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  input : Readable (inputBuffer s) a
  output : Writable (outputBuffer s) a
  stackRead : Readable (stackBuffer s) a
  stackWrite : Writable (stackBuffer s) a
  returns : Readable (returnBuffer s) a
  table : Readable (modulusTable base) a
  exp : Readable (exponentTable base) a
  seven : Readable (sevenTable base) a
  stackSeven : (stackBuffer s).Disjoint (sevenTable base)
  outputSeven : (outputBuffer s).Disjoint (sevenTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  stackReturn : (stackBuffer s).Disjoint (returnBuffer s)
  outputReturn : (outputBuffer s).Disjoint (returnBuffer s)
  outputTable : (outputBuffer s).Disjoint (modulusTable base)
  outputExponent : (outputBuffer s).Disjoint (exponentTable base)
  separated : (outputBuffer s).Disjoint (inputBuffer s)
  code : ∀ r : Image, loaded ((family base).bytes r) ((family base).address r) s
  access : ∀ r : Image, CodeAuthority ((family base).bytes r) ((family base).address r) a
  powerCodeValid : (Crypto.Secp256k1.ModPow.X86_64.codeRegion (LiftX.X86_64.powerBase (liftBase base))).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (LiftX.X86_64.powerBase (liftBase base))).Valid
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.readSize .q ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent
  affinePowerCanonical : X86.canonical (PointAffine.X86_64.powerBase (affineBase base)) = true
  affinePowerReturnCanonical : X86.canonical (affineBase base + 79#64) = true
  affineTable : Readable (affineModulusTable base) a
  affineExp : Readable (affineExponentTable base) a
  affineStackTable : (stackBuffer s).Disjoint (affineModulusTable base)
  affineStackExponent : (stackBuffer s).Disjoint (affineExponentTable base)
  affineOutputTable : (outputBuffer s).Disjoint (affineModulusTable base)
  affineOutputExponent : (outputBuffer s).Disjoint (affineExponentTable base)
  affinePowerCodeValid : (Crypto.Secp256k1.ModPow.X86_64.codeRegion (PointAffine.X86_64.powerBase (affineBase base))).Valid
  affineMultiplyCodeValid : (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (PointAffine.X86_64.powerBase (affineBase base))).Valid
  affinePrimeWord : (readLimbs s.mem (affineModulusTable base).base).value = prime
  affineInverseWord : (s.mem.readSize .q ((affineModulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  affineOneWord : (readLimbs s.mem ((affineModulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  affineExponentWord : (readLimbs s.mem (affineExponentTable base).base).value = PointAffine.exponent

end Crypto.Secp256k1.Decompress.X86_64
