import Proofs.Secp256k1ECDH.RISCVStart
import Proofs.Secp256k1ECDH.Agreement
import Proofs.Secp256k1LiftX.RISCVInvocation
import Proofs.Secp256k1PointAffine.RISCVInvocation

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PointAdd (prime)
open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlot_index)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (Op execute scalar CodeGrants
  DataGrants dataEvents dataEvents_append data_grants_of_events aligned_add)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct Readable Writable codeRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 18500
set_option maxHeartbeats 7500000

def inputBuffer (s : CPU) : Region := peerInput s
def stackBuffer (s : CPU) : Region := frame s
def projective (s : CPU) : Region := regionSlice (stackBuffer s) 1024 96
def modulusTable (base : BitVec 64) := LiftX.RISCV64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.RISCV64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.RISCV64.exponentTable (liftBase base)

structure LiftRequirements (base : Addr) (s : CPU) : Prop where
  aligned : base.toNat % 2 = 0
  stackAvailable : 1392 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  input : Readable s.mem (inputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exp : Readable s.mem (exponentTable base)
  seven : Readable s.mem (sevenTable base)
  stackSeven : (stackBuffer s).Disjoint (sevenTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  code : Loaded (imagesAt base) s.mem
  fieldExec : ∀ op, CodeGrants ((imagesAt base).bytes (.lift (.field op))) (LiftX.RISCV64.fieldBase (liftBase base) op) s
  wrapperExec : CodeGrants ((imagesAt base).bytes (.lift .wrapper)) (liftBase base) s
  codeExtent : ∀ r, (ModPow.RISCV64.codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).Valid
  codeAligned : ∀ r, ((LiftX.RISCV64.powerImages (liftBase base)).address r).toNat % 2 = 0
  codeExec : ∀ r, s.mem.canExec (ModPow.RISCV64.codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).base (ModPow.RISCV64.codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).bytes = true
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent

theorem projective_base (s : CPU) :
    (projective s).base = s.reg 2 - 400#64 + 32#64 := by
  unfold projective stackBuffer frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change s.reg 2 - 368#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.ECDH.RISCV64
