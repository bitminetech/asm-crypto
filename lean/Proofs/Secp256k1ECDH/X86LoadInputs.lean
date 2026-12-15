import Proofs.Secp256k1ECDH.X86Start
import Proofs.Secp256k1ECDH.Agreement
import Proofs.Secp256k1LiftX.X86Invocation
import Proofs.Secp256k1PointAffine.X86Invocation

namespace Crypto.Secp256k1.ECDH.X86_64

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

def inputBuffer (s : Cpu) : Region := peerInput s
def stackBuffer (s : Cpu) : Region := frame s
def projective (s : Cpu) : Region := regionSlice (stackBuffer s) 952 96
def liftSlot (s : Cpu) : Region := regionSlice (stackBuffer s) 912 8
def modulusTable (base : BitVec 64) := LiftX.X86_64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.X86_64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.X86_64.exponentTable (liftBase base)

structure LiftRequirements (base : Val) (a : Authority) (s : Cpu) : Prop where
  stackAvailable : 1264 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  liftCanonical : X86.canonical (liftBase base) = true
  liftLink : X86.canonical (base + 39#64) = true
  powerCanonical : X86.canonical (LiftX.X86_64.powerBase (liftBase base)) = true
  callReturn : ∀ i, X86.canonical (liftBase base + BitVec.ofNat 64 (LiftX.X86_64.linkOffset i)) = true
  callTarget : ∀ i, X86.canonical (liftBase base + BitVec.ofNat 64 (LiftX.X86_64.targetOffset i)) = true
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  input : Readable (inputBuffer s) a
  stackRead : Readable (stackBuffer s) a
  stackWrite : Writable (stackBuffer s) a
  table : Readable (modulusTable base) a
  exp : Readable (exponentTable base) a
  seven : Readable (sevenTable base) a
  stackSeven : (stackBuffer s).Disjoint (sevenTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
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

theorem projective_base (s : Cpu) :
    (projective s).base = s.regs.get .rsp - 344#64 + 32#64 := by
  unfold projective stackBuffer frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change s.regs.get .rsp - 312#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.ECDH.X86_64
