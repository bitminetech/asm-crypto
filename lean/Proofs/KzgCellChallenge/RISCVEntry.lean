import Proofs.KzgCellChallenge.RISCVGuardPath
import Proofs.KzgCellChallenge.RISCVAfterHash

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions ShaCode frameSlot)
open Crypto.Poly1305.RISCV64 (execute loaded CodeGrants)
open Crypto.Keccak256 (byteLength)

structure Entry (base : Addr) where
  cpu : CPU
  args : Inputs
  request : args.Layout
  requestAddress : cpu.reg 10#5 = request.base
  encoded : EncodedRequest cpu.mem args request
  bounded : 48 + 48 * args.commitments.size + 2112 * args.entries.size < 2 ^ 61
  extent : Nat
  accessible : (⟨cpu.reg 11#5, extent⟩ : Region).Valid
  header : 8 ≤ extent
  headerValue : (cpu.mem.read64 (cpu.reg 11#5)).toNat = extent
  pc : cpu.pc = base
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  code : loaded prefixBytes base cpu
  placement : ChunkCodePlacement prefixBytes base cpu.mem
  reads : Loads cpu

variable {base : Addr} {image : Image}

def Entry.need (c : Entry base) := scratchBytes c.args.commitments.size c.args.entries.size

theorem Entry.threshold (c : Entry base) : (required c.cpu).toNat = c.need := by
  have m : c.cpu.mem.read64 (c.request.base + 0#64) = BitVec.ofNat 64 c.args.commitments.size :=
    c.encoded.header 0
  have n : c.cpu.mem.read64 (c.request.base + 16#64) = BitVec.ofNat 64 c.args.entries.size :=
    c.encoded.header 2
  rw [BitVec.add_zero] at m
  rw [required, c.requestAddress, m, n]
  exact scratch_exact _ _ c.bounded

theorem Entry.grants (c : Entry base) : CodeGrants prefixBytes base c.cpu := by
  refine ⟨by have := c.baseAligned; omega, ?_⟩
  have h := c.placement.executable
  unfold Arm64.Memory.canExec at h ⊢
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    (fun j hj => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp h j (by omega))

def work (s : CPU) := s.reg 11#5 + 8#64

def invocationScope (image : Image) (base : Addr) (c : Entry base) :=
  scope c.request (codeRegions image (base + 64#64) (work c.cpu)) (c.cpu.reg 12#5) (work c.cpu) (frame c.cpu)

structure Enough (image : Image) (base : Addr) extends Entry base where
  sufficient : toEntry.need ≤ extent
  stackAvailable : 592 ≤ (cpu.reg 2#5).toNat
  geometry : Geometry args request (codeRegions image (base + 64#64) (work cpu))
    (cpu.reg 12#5) (work cpu) (frame cpu)
  readable : ∀ p, (invocationScope image base toEntry).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (invocationScope image base toEntry).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (invocationScope image base toEntry) cpu.mem
  ram : ∀ p, (invocationScope image base toEntry).protected p → RAMWindow p 1
  wrapper : loaded image.chunks (base + 64#64) cpu
  bodyPlacement : ChunkCodePlacement image.chunks (base + 64#64) cpu.mem
  hash : ShaCode (shaBase image (base + 64#64)) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion (base + 64#64)).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.read64 ((domainRegion (base + 64#64)).base + 8#64) = 0x5f31565f5f484354#64
  digestImage : Digest.Loaded (digestBase image (base + 64#64)) cpu
  digestAlign : (digestBase image (base + 64#64)).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image (base + 64#64))).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image (base + 64#64))).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image (base + 64#64))).base.toNat % 8 = 0


/-- Keep the concrete branch execution behind an equation while composing
the schedule, so projection proofs never normalize the symbolic CPU. -/
@[irreducible] def guarded (s : CPU) := execute checkOps s

theorem guard_ready (s : CPU) : Ready s (guarded s) := by
  unfold guarded; exact guard_effect s

theorem guarded_link (s : CPU) : (guarded s).reg 1#5 = s.reg 1#5 := by
  unfold guarded; exact guard_link s

theorem frame_eq (s : CPU) : frame (guarded s) = frame s := by
  unfold frame
  rw [(guard_ready s).stack]

def Enough.body (c : Enough image base) : FullInvocation image (base + 64#64) := by
  have h := guard_ready c.cpu
  have large : (required c.cpu).toNat ≤ (c.cpu.mem.read64 (c.cpu.reg 11#5)).toNat := by
    rw [c.threshold, c.headerValue]; exact c.sufficient
  refine { cpu := guarded c.cpu, args := c.args, request := c.request
           requestAddress := h.request.trans c.requestAddress
           encoded := ?_, pc := ?_, baseAligned := ?_, stackAligned := ?_, availableStack := ?_
           returnAligned := ?_, geometry := ?_, readable := ?_, writable := ?_, permissions := ?_
           ram := ?_, wrapper := ?_, placement := ?_, hash := ?_, domainLow := ?_, domainHigh := ?_
           digestImage := ?_, digestAlign := c.digestAlign, multiplyAlign := c.multiplyAlign
           radixAlign := c.radixAlign, constantsAlign := c.constantsAlign }
  · rw [h.memory]; exact c.encoded
  · rw [h.pc, if_pos large, c.pc]
  · have := c.baseAligned; rw [BitVec.toNat_add, show (64#64).toNat = 64 from rfl]; omega
  · rw [h.stack]; exact c.stackAligned
  · rw [h.stack]; exact c.stackAvailable
  · rw [guarded_link]; exact c.returnAligned
  · rw [h.result, h.work, frame_eq]; exact c.geometry
  · rw [h.result, h.work, frame_eq, h.memory]; exact c.readable
  · rw [h.result, h.work, frame_eq, h.memory]; exact c.writable
  · rw [h.result, h.work, frame_eq, h.memory]; exact c.permissions
  · rw [h.result, h.work, frame_eq]; exact c.ram
  · unfold loaded; rw [h.memory]; exact c.wrapper
  · rw [h.memory]; exact c.bodyPlacement
  · rw [h.memory]; exact c.hash
  · rw [h.memory]; exact c.domainLow
  · rw [h.memory]; exact c.domainHigh
  · constructor
    · intro i; unfold loaded; rw [h.memory]; exact c.digestImage.code i
    · rw [h.memory]; exact c.digestImage.executable
    · rw [h.memory]; exact c.digestImage.radix
    · rw [h.memory]; exact c.digestImage.modulus
    · rw [h.memory]; exact c.digestImage.inverse

#print axioms Enough.body
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
