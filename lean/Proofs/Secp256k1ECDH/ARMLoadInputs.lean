import Proofs.Secp256k1ECDH.ARMStart
import Proofs.Secp256k1ECDH.Agreement
import Proofs.Secp256k1LiftX.ARMInvocation
import Proofs.Secp256k1PointAffine.ARMInvocation

namespace Crypto.Secp256k1.ECDH.ARM64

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

def inputBuffer (s : State) : Region := peerInput s
def stackBuffer (s : State) : Region := frame s
def projective (s : State) : Region := regionSlice (stackBuffer s) 960 96
def modulusTable (base : BitVec 64) := LiftX.ARM64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.ARM64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.ARM64.exponentTable (liftBase base)

structure LiftRequirements (base : BitVec 64) (s : State) : Prop where
  aligned : base.toNat % 4 = 0
  stackAvailable : 1312 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  inputAlignment : (inputBuffer s).base.toNat % 8 = 0
  constantsAlignment : (modulusTable base).base.toNat % 8 = 0
  sevenAlignment : (sevenTable base).base.toNat % 8 = 0
  exponentAlignment : (exponentTable base).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exponent : Readable s.mem (exponentTable base)
  seven : Readable s.mem (sevenTable base)
  stackSeven : (stackBuffer s).Disjoint (sevenTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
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

theorem projective_base (s : State) :
    (projective s).base = s.sp - 384#64 + 32#64 := by
  unfold projective stackBuffer frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change s.sp - 352#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.ECDH.ARM64
