import Proofs.Secp256k1LiftX.RISCVLeaf
import Proofs.Secp256k1LiftX.RISCVPowerInvocation
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.Secp256k1.LiftX.RISCV64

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
def outputBuffer (s : CPU) : Region := ⟨s.reg 11, 96⟩
def stackBuffer (s : CPU) : Region := stackRegion (s.reg 2) 544
open LiftXImage.RISCV64 (modulusDelta sevenDelta exponentDelta)

def modulusTable (base : Addr) : Region := ⟨base + BitVec.ofNat 64 modulusDelta, 104⟩
def sevenTable (base : Addr) : Region := ⟨base + BitVec.ofNat 64 sevenDelta, 32⟩
def exponentTable (base : Addr) : Region := ⟨base + BitVec.ofNat 64 exponentDelta, 32⟩

def nestedStack (s : CPU) : Region := regionSlice (stackBuffer s) 0 240
def localsArea (s : CPU) : Region := regionSlice (stackBuffer s) 240 192
def savedArea (s : CPU) : Region := regionSlice (stackBuffer s) 432 112
def work (s : CPU) : WorkingMemory := ⟨localsArea s, outputBuffer s⟩

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  aligned : base.toNat % 2 = 0
  stackAvailable : 544 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  outputRead : Readable s.mem (outputBuffer s)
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
  fieldExec : ∀ op, CodeGrants ((imagesAt base).bytes (.field op)) (fieldBase base op) s
  wrapperExec : CodeGrants ((imagesAt base).bytes .wrapper) base s
  codeExtent : ∀ r, (codeRegion (powerBase base) r).Valid
  codeAligned : ∀ r, ((powerImages base).address r).toNat % 2 = 0
  codeExec : ∀ r, s.mem.canExec (codeRegion (powerBase base) r).base (codeRegion (powerBase base) r).bytes = true
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent

theorem Invocation.work_valid {base : Addr} {s : CPU} (c : Invocation base s) : (work s).Valid := by
  have stack := c.stackRead.extent
  have fits : 240 + 192 ≤ (stackBuffer s).bytes := by change 240 + 192 ≤ 544; decide
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ _ _ stack fits,c.output.extent,rfl,rfl,
    Crypto.HMACSHA256.disjoint_subsets c.stackOutput
      (Crypto.HMACSHA256.regionSlice_inside _ 240 192 stack fits) (fun _ h => h)⟩

theorem Invocation.nested_locals {base : Addr} {s : CPU} (c : Invocation base s) :
    (nestedStack s).Disjoint (localsArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide)
    (by change 240 + 192 ≤ 544; decide)

theorem Invocation.locals_saved {base : Addr} {s : CPU} (c : Invocation base s) :
    (localsArea s).Disjoint (savedArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by exact Nat.le_refl 544)

end Crypto.Secp256k1.LiftX.RISCV64
