import Proofs.KzgChallenge.RISCVMetadata
import Proofs.KzgChallenge.RISCVHash
import Proofs.KzgFrFromDigest.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU callerImage)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions ShaCode)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def blobRegion (s : CPU) : Region := ⟨s.reg 10#5, 131072⟩
def commitmentRegion (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def resultRegion (s : CPU) : Region := ⟨s.reg 13#5, 32⟩
def capacityRegion (s : CPU) : Region := ⟨s.reg 12#5, 8⟩
def scratchData (s : CPU) := s.reg 12#5 + 8#64
def workRegion (s : CPU) : Region := workspace (scratchData s)
def domainRegion (base : Addr) : Region := ⟨base + 0x3560#64, 16⟩
def ownedStack (s : CPU) : Region := ⟨s.reg 2#5 - 592#64, 592⟩
def codeRegion (image : Image) (base : Addr) : Region := ⟨base, byteLength image.chunks + 2⟩
def digestBase (image : Image) (base : Addr) : Addr := base + BitVec.ofInt 64 image.linked.digestOffset

def sharedRegions (image : Image) (base : Addr) (s : CPU) : List Region :=
  let d := digestBase image base
  [blobRegion s, commitmentRegion s, capacityRegion s, domainRegion base, codeRegion image base,
   callerImage (hashTarget image base), Crypto.Kzg.FrFromDigest.RISCV64.imageRegion d .canonical,
   Crypto.Kzg.FrFromDigest.RISCV64.imageRegion d .multiply,
   Crypto.Kzg.FrFromDigest.RISCV64.radixRegion d, Crypto.Kzg.FrFromDigest.RISCV64.constantRegion d]

def exclusiveRegions (s : CPU) : List Region := [resultRegion s, workRegion s, ownedStack s]

def scope (image : Image) (base : Addr) (s : CPU) : BorrowScope where
  shared p := ∃ r ∈ sharedRegions image base s, r.Contains p
  exclusive p := ∃ r ∈ exclusiveRegions s, r.Contains p

structure Invocation (image : Image) (base : Addr) where
  cpu : CPU
  blob : Blob
  commitment : Bytes48
  pc : cpu.pc = base
  baseAligned : base.toNat % 8 = 0
  enough : 131240 ≤ (cpu.mem.read64 (cpu.reg 12#5)).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  availableStack : 592 ≤ (cpu.reg 2#5).toNat
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  aligned : ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu], r.base.toNat % 8 = 0
  valid : ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid
  borrow : ∀ w ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, w.Disjoint r
  resultWork : (resultRegion cpu).Disjoint (workRegion cpu)
  stackResult : (ownedStack cpu).Disjoint (resultRegion cpu)
  stackWork : (ownedStack cpu).Disjoint (workRegion cpu)
  readable : ∀ p, (scope image base cpu).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope image base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope image base cpu) cpu.mem
  wrapper : loaded image.chunks base cpu
  wrapperExecutable : cpu.mem.canExec base (byteLength image.chunks + 2) = true
  hash : ShaCode (hashTarget image base) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  blobBytes : ∀ i : Fin 131072, cpu.mem.read8 ((blobRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk blob.toArray)[i.val]!.toBitVec
  commitmentBytes : ∀ i : Fin 48, cpu.mem.read8 ((commitmentRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk commitment.toArray)[i.val]!.toBitVec

theorem Invocation.wrapper_grants {image : Image} {base : Addr} (c : Invocation image base) :
    CodeGrants image.chunks base c.cpu := by
  refine ⟨by have := c.baseAligned; omega, ?_⟩
  have bytes := c.wrapperExecutable
  unfold Arm64.Memory.canExec at bytes ⊢
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    (fun j hj => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp bytes j (by omega))

end Crypto.Kzg.Challenge.RISCV64
