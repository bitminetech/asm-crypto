import Proofs.Secp256k1LiftX.ARMLeaf
import Proofs.Secp256k1LiftX.ARMPowerInvocation
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.Secp256k1.LiftX.ARM64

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
def outputBuffer (s : State) : Region := ⟨s.readReg64 .x1, 96⟩
def stackBuffer (s : State) : Region := stackRegion s.sp 480
open LiftXImage.ARM64 (modulusDelta sevenDelta exponentDelta)

def modulusTable (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 modulusDelta, 104⟩
def sevenTable (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 sevenDelta, 32⟩
def exponentTable (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 exponentDelta, 32⟩

def nestedStack (s : State) : Region := regionSlice (stackBuffer s) 0 192
def localsArea (s : State) : Region := regionSlice (stackBuffer s) 192 192
def savedArea (s : State) : Region := regionSlice (stackBuffer s) 384 96
def work (s : State) : WorkingMemory := ⟨localsArea s, outputBuffer s⟩

structure Invocation (base : BitVec 64) (s : State) : Prop where
  start : s.pc = base
  aligned : base.toNat % 4 = 0
  live : s.status = .Running
  stackAvailable : 480 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  inputAlignment : (inputBuffer s).base.toNat % 8 = 0
  outputAlignment : (outputBuffer s).base.toNat % 8 = 0
  constantsAlignment : (modulusTable base).base.toNat % 8 = 0
  sevenAlignment : (sevenTable base).base.toNat % 8 = 0
  exponentAlignment : (exponentTable base).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  resultReadable : Readable s.mem (outputBuffer s)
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
  powerCodeValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (powerBase base)).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (powerBase base)).Valid
  stackPowerCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (powerBase base))
  stackMultiplyCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (powerBase base))
  loaded : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent

theorem Invocation.work_valid {base : BitVec 64} {s : State} (c : Invocation base s) : (work s).Valid := by
  have stack := c.stackRead.valid
  have fits : 192 + 192 ≤ (stackBuffer s).bytes := by change 192 + 192 ≤ 480; decide
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ _ _ stack fits,c.output.valid,rfl,rfl,
    Crypto.HMACSHA256.disjoint_subsets c.stackOutput
      (Crypto.HMACSHA256.regionSlice_inside _ 192 192 stack fits) (fun _ h => h)⟩

theorem Invocation.nested_locals {base : BitVec 64} {s : State} (c : Invocation base s) :
    (nestedStack s).Disjoint (localsArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide)
    (by change 192 + 192 ≤ 480; decide)

theorem Invocation.locals_saved {base : BitVec 64} {s : State} (c : Invocation base s) :
    (localsArea s).Disjoint (savedArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (by exact Nat.le_refl 480)

end Crypto.Secp256k1.LiftX.ARM64
