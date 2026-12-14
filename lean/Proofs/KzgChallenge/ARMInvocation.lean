import Proofs.KzgChallenge.ARMSha
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgChallenge.ARMHeader

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

abbrev Word := BitVec 64

def blobRegion (s : State) : Region := ⟨s.readReg64 .x0, 131072⟩
def commitmentRegion (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def resultRegion (s : State) : Region := ⟨s.readReg64 .x3, 32⟩
def workRegion (s : State) : Region := workspace ((scratchData s))
def capacityRegion (s : State) : Region := ⟨s.readReg64 .x2, 8⟩
def domainRegion (base : Word) : Region := ⟨base + 0x4150#64, 16⟩
def frame (s : State) : Region := stackRegion s.sp 512

def sharedRegions (image : Image) (base : Word) (s : State) : List Region :=
  let d := address image base .digest
  [blobRegion s, commitmentRegion s, domainRegion base, capacityRegion s, ⟨base, 232⟩,
   hashRegion image base,
   Crypto.Kzg.FrFromDigest.ARM64.codeRegion d, Crypto.Kzg.FrFromDigest.ARM64.multiplyRegion d,
   Crypto.Kzg.FrFromDigest.ARM64.radixRegion d, Crypto.Kzg.FrFromDigest.ARM64.constantsRegion d]

def exclusiveRegions (s : State) : List Region := [resultRegion s, workRegion s, frame s]

def scope (image : Image) (base : Word) (s : State) : BorrowScope where
  shared p := ∃ r ∈ sharedRegions image base s, r.Contains p
  exclusive p := ∃ r ∈ exclusiveRegions s, r.Contains p

structure Invocation (image : Image) (base : Word) where
  cpu : State
  original : State
  projected : cpu = Crypto.BlsFp12Mul.ARM64.view (scope image base cpu) original
  originalCode : ∀ r, (text image base r).CodeLoaded original.mem
  blob : Blob
  commitment : Bytes48
  pc : cpu.pc = base
  baseAligned : base.toNat % 16 = 0
  running : cpu.status = .Running
  enough : 131240 ≤ (cpu.mem.read64 (cpu.readReg64 .x2)).toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  stackAvailable : 512 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  aligned : ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu], r.base.toNat % 8 = 0
  valid : ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid
  borrow : ∀ w ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, w.Disjoint r
  resultWork : (resultRegion cpu).Disjoint (workRegion cpu)
  frameResult : (frame cpu).Disjoint (resultRegion cpu)
  frameWork : (frame cpu).Disjoint (workRegion cpu)
  readable : ∀ p, (scope image base cpu).protected p → cpu.mem.canRead p 1 = true
  write : ∀ p, (scope image base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  authority : ScopedPermissions (scope image base cpu) cpu.mem
  load : ∀ r, (text image base r).CodeLoaded cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (address image base .digest)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (address image base .digest)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion
    (address image base .digest)).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  blobBytes : ∀ i : Fin 131072, cpu.mem.read8 ((blobRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk blob.toArray)[i.val]!.toBitVec
  commitmentBytes : ∀ i : Fin 48, cpu.mem.read8 ((commitmentRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk commitment.toArray)[i.val]!.toBitVec

def Invocation.Environment {image : Image} {base : Word} (c : Invocation image base) :=
  BorrowEnvironment (scope image base c.cpu) (fun _ => True)

theorem Invocation.shared_valid {image : Image} {base : Word}
    (c : Invocation image base) {r : Region} (member : r ∈ sharedRegions image base c.cpu) : r.Valid :=
  c.valid r (List.mem_append_left _ member)

theorem Invocation.exclusive_valid {image : Image} {base : Word}
    (c : Invocation image base) {r : Region} (member : r ∈ exclusiveRegions c.cpu) : r.Valid :=
  c.valid r (List.mem_append_right _ member)

theorem Invocation.read_shared {image : Image} {base : Word}
    (c : Invocation image base) {r : Region} (member : r ∈ sharedRegions image base c.cpu)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    c.cpu.mem.canRead (r.base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_read _ _ (c.shared_valid member) (fun p hit => c.readable p (.inl ⟨r, member, hit⟩)) off bytes fits

theorem Invocation.write_exclusive {image : Image} {base : Word}
    (c : Invocation image base) {r : Region} (member : r ∈ exclusiveRegions c.cpu)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    c.cpu.mem.canWrite (r.base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_write _ _ (c.exclusive_valid member) (fun p hit => c.write p ⟨r, member, hit⟩) off bytes fits

end Crypto.Kzg.Challenge.ARM64
