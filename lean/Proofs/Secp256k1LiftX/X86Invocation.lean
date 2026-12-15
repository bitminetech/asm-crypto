import Proofs.Secp256k1LiftX.X86Leaf
import Proofs.Secp256k1LiftX.X86PowerInvocation
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.Secp256k1.LiftX.X86_64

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
def outputBuffer (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def stackBuffer (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 464
def returnBuffer (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
open LiftXImage.X86_64 (modulusDelta sevenDelta exponentDelta)

def modulusTable (base : Val) : Region := ⟨base + BitVec.ofNat 64 modulusDelta, 104⟩
def sevenTable (base : Val) : Region := ⟨base + BitVec.ofNat 64 sevenDelta, 32⟩
def exponentTable (base : Val) : Region := ⟨base + BitVec.ofNat 64 exponentDelta, 32⟩

def nestedStack (s : Cpu) : Region := regionSlice (stackBuffer s) 0 216
def localsArea (s : Cpu) : Region := regionSlice (stackBuffer s) 216 192
def savedArea (s : Cpu) : Region := regionSlice (stackBuffer s) 416 48
def work (s : Cpu) : WorkingMemory := ⟨localsArea s, outputBuffer s⟩

def returnSlot (s : Cpu) : Region := regionSlice (stackBuffer s) 208 8
def childStack (s : Cpu) : Region := regionSlice (stackBuffer s) 0 208

structure Invocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackAvailable : 464 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (s.mem.readSize .q (returnBuffer s).base) = true
  powerCanonical : X86.canonical (powerBase base) = true
  callReturn : ∀ i, X86.canonical (base + BitVec.ofNat 64 (linkOffset i)) = true
  callTarget : ∀ i, X86.canonical (base + BitVec.ofNat 64 (targetOffset i)) = true
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  input : Readable (inputBuffer s) a
  output : Writable (outputBuffer s) a
  outputRead : Readable (outputBuffer s) a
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
  code : ∀ r : Image, loaded r.bytes (r.address base) s
  access : ∀ r : Image, CodeAuthority r.bytes (r.address base) a
  powerCodeValid : (Crypto.Secp256k1.ModPow.X86_64.codeRegion (powerBase base)).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (powerBase base)).Valid
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.readSize .q ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent

theorem Invocation.work_valid {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) : (work s).Valid := by
  have stack := c.stackRead.extent
  have fits : 216 + 192 ≤ (stackBuffer s).bytes := by change 216 + 192 ≤ 464; decide
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ _ _ stack fits,c.output.extent,rfl,rfl,
    Crypto.HMACSHA256.disjoint_subsets c.stackOutput
      (Crypto.HMACSHA256.regionSlice_inside _ 216 192 stack fits) (fun _ h => h)⟩

theorem Invocation.nested_locals {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (nestedStack s).Disjoint (localsArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide)
    (by change 216 + 192 ≤ 464; decide)

theorem Invocation.locals_saved {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (localsArea s).Disjoint (savedArea s) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by exact Nat.le_refl 464)

end Crypto.Secp256k1.LiftX.X86_64
