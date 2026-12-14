import Proofs.KzgCellChallenge.RISCVScheduleSegment
import Proofs.KzgCellChallenge.Request
import Proofs.KzgFrFromDigest.RISCVInvocation
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU callerImage)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions ShaCode)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.Keccak256 (byteLength)

def shaBase (image : Image) (base : Addr) : Addr := base + BitVec.ofInt 64 image.linked.shaOffset
def digestBase (image : Image) (base : Addr) : Addr := base + BitVec.ofInt 64 image.linked.digestOffset
def frame (s : CPU) : Region := ⟨s.reg 2#5 - 592#64, 592⟩
def domainRegion (base : Addr) : Region := ⟨base + 7216#64, 16⟩
def codeRegion (image : Image) (base : Addr) : Region := ⟨base, byteLength image.chunks + 2⟩

def codeRegions (image : Image) (base work : Addr) : List Region :=
  let d := digestBase image base
  [domainRegion base, codeRegion image base, callerImage (shaBase image base),
    Crypto.Kzg.FrFromDigest.RISCV64.imageRegion d .canonical,
    Crypto.Kzg.FrFromDigest.RISCV64.imageRegion d .multiply,
    Crypto.Kzg.FrFromDigest.RISCV64.radixRegion d, Crypto.Kzg.FrFromDigest.RISCV64.constantRegion d,
    ⟨base - 64#64, 64⟩, ⟨work - 8#64, 8⟩]

structure Invocation (image : Image) (base : Addr) where
  cpu : CPU
  args : Inputs
  request : args.Layout
  requestAddress : cpu.reg 11#5 = request.base
  encoded : EncodedRequest cpu.mem args request
  pc : cpu.pc = base
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  availableStack : 592 ≤ (cpu.reg 2#5).toNat
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  geometry : Geometry args request (codeRegions image base (cpu.reg 12#5)) (cpu.reg 10#5) (cpu.reg 12#5) (frame cpu)
  readable : ∀ p, (scope request (codeRegions image base (cpu.reg 12#5)) (cpu.reg 10#5) (cpu.reg 12#5)
    (frame cpu)).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope request (codeRegions image base (cpu.reg 12#5)) (cpu.reg 10#5) (cpu.reg 12#5)
    (frame cpu)).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope request (codeRegions image base (cpu.reg 12#5)) (cpu.reg 10#5) (cpu.reg 12#5)
    (frame cpu)) cpu.mem
  ram : ∀ p, (scope request (codeRegions image base (cpu.reg 12#5)) (cpu.reg 10#5) (cpu.reg 12#5)
    (frame cpu)).protected p → RAMWindow p 1
  wrapper : loaded image.chunks base cpu
  placement : ChunkCodePlacement image.chunks base cpu.mem
  hash : ShaCode (shaBase image base) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f5f484354#64

def Invocation.scope {image : Image} {base : Addr} (c : Invocation image base) : BorrowScope :=
  Crypto.Kzg.CellChallenge.scope c.request (codeRegions image base (c.cpu.reg 12#5)) (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu)

theorem Invocation.wrapper_grants {image : Image} {base : Addr} (c : Invocation image base) :
    CodeGrants image.chunks base c.cpu := by
  refine ⟨by have := c.baseAligned; omega, ?_⟩
  have bytes := c.placement.executable
  unfold Arm64.Memory.canExec at bytes ⊢
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    (fun j hj => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp bytes j (by omega))

end Crypto.Kzg.CellChallenge.RISCV64
