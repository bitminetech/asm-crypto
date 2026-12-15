import Proofs.Secp256k1Decompress.RISCVLinked
import Proofs.Secp256k1Decompress.Arithmetic
import Proofs.Secp256k1LiftX.RISCVInvocation
import Proofs.Secp256k1PointAffine.RISCVInvocation

namespace Crypto.Secp256k1.Decompress.RISCV64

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

def inputBuffer (s : CPU) : Region := ⟨s.reg 10, 33⟩
def outputBuffer (s : CPU) : Region := ⟨s.reg 11, 64⟩
def stackBuffer (s : CPU) : Region := stackRegion (s.reg 2) 816
def modulusTable (base : BitVec 64) := LiftX.RISCV64.modulusTable (liftBase base)
def sevenTable (base : BitVec 64) := LiftX.RISCV64.sevenTable (liftBase base)
def exponentTable (base : BitVec 64) := LiftX.RISCV64.exponentTable (liftBase base)
def affineModulusTable (base : BitVec 64) := PointAffine.RISCV64.modulusTable (affineBase base)
def affineExponentTable (base : BitVec 64) := PointAffine.RISCV64.exponentTable (affineBase base)

def nestedStack (s : CPU) : Region := regionSlice (stackBuffer s) 0 544
def localsArea (s : CPU) : Region := regionSlice (stackBuffer s) 544 160
def savedArea (s : CPU) : Region := regionSlice (stackBuffer s) 704 112
def projective (s : CPU) : Region := regionSlice (stackBuffer s) 544 96
def coordinatesArea (s : CPU) : Region := regionSlice (stackBuffer s) 640 64
def liftStack (s : CPU) : Region := regionSlice (stackBuffer s) 0 544
def affineStack (s : CPU) : Region := regionSlice (stackBuffer s) 144 400

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  aligned : base.toNat % 2 = 0
  stackAvailable : 816 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exp : Readable s.mem (exponentTable base)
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
  code : Loaded (imagesAt base) s.mem
  mainExec : CodeGrants ((imagesAt base).bytes .main) base s
  fieldExec : ∀ op, CodeGrants ((imagesAt base).bytes (.lift (.field op))) (LiftX.RISCV64.fieldBase (liftBase base) op) s
  wrapperExec : CodeGrants ((imagesAt base).bytes (.lift .wrapper)) (liftBase base) s
  codeExtent : ∀ r, (codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).Valid
  codeAligned : ∀ r, ((LiftX.RISCV64.powerImages (liftBase base)).address r).toNat % 2 = 0
  codeExec : ∀ r, s.mem.canExec (codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).base (codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).bytes = true
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent
  affineTable : Readable s.mem (affineModulusTable base)
  affineExp : Readable s.mem (affineExponentTable base)
  affineStackTable : (stackBuffer s).Disjoint (affineModulusTable base)
  affineStackExponent : (stackBuffer s).Disjoint (affineExponentTable base)
  affineOutputTable : (outputBuffer s).Disjoint (affineModulusTable base)
  affineOutputExponent : (outputBuffer s).Disjoint (affineExponentTable base)
  affineWrapperExec : CodeGrants ((imagesAt base).bytes (.affine .wrapper)) (affineBase base) s
  affineCodeExtent : ∀ r, (codeRegion (PointAffine.RISCV64.powerBase (affineBase base)) r).Valid
  affineCodeAligned : ∀ r, ((PointAffine.RISCV64.powerImages (affineBase base)).address r).toNat % 2 = 0
  affineCodeExec : ∀ r, s.mem.canExec (codeRegion (PointAffine.RISCV64.powerBase (affineBase base)) r).base (codeRegion (PointAffine.RISCV64.powerBase (affineBase base)) r).bytes = true
  affinePrimeWord : (readLimbs s.mem (affineModulusTable base).base).value = prime
  affineInverseWord : (s.mem.read64 ((affineModulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  affineOneWord : (readLimbs s.mem ((affineModulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  affineExponentWord : (readLimbs s.mem (affineExponentTable base).base).value = PointAffine.exponent

end Crypto.Secp256k1.Decompress.RISCV64
