import Proofs.BlsG2Neg.RISCV64Equal
import Proofs.KzgVerifyBlobKzgProofBatch.PacketNeg
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.RISCV64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def siteCall (_ctx : Context) : Dispatch.Call := (1096,"crypto_bls_g2_neg",-26160)
def target (ctx : Context) := Dispatch.target ctx.profile (siteCall ctx) ctx.base
def link (ctx : Context) := Dispatch.link 4 (siteCall ctx) ctx.base

structure Site (ctx : Context) (r : Region) (cfg : Address) (s : CPU) : Prop where
  src : source s = setupAddress cfg
  dst : destination s = (slot r 525080 288).base
  ret : s.reg 1#5 = link ctx
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
  pc : s.pc = (target ctx)
  nativeImage : ∀ image : Image, loaded image.bytes (image.address (target ctx)) s
  baseAligned : (target ctx).toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackRoom : 224 ≤ (s.reg 2#5).toNat
  inputAligned : (source s).toNat % 8 = 0
  returnAligned : (s.reg 1#5).toNat % 2 = 0
  inputExtent : (pointRegion (source s)).Valid
  frameExtent : (frameRegion s).Valid
  imageExtent : ∀ image, (imageRegion (target ctx) image).Valid
  poolExtent : (poolRegion (target ctx)).Valid
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords s (poolRegion (target ctx)).base = Crypto.BlsFpNeg.modulusWords
  frameSource : (frameRegion s).Disjoint (pointRegion (source s))
  separation : ∀ p, (scope (target ctx) s).shared p → ¬(scope (target ctx) s).exclusive p
  nativeExecutable : ∀ image : Image, s.mem.canExec (image.address (target ctx)) (byteLength image.bytes + 2) = true
  readable : ∀ p, (pointRegion (source s)).Contains p ∨ (frameRegion s).Contains p ∨ (poolRegion (target ctx)).Contains p →
    s.mem.canRead p 1 = true
  writable : ∀ p, (scope (target ctx) s).exclusive p → s.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope (target ctx) s) s.mem

variable {ctx : Context} {v : Input} {r : Region} {cfg : Address} {s t : CPU}

def Site.child (h : Site ctx r cfg s) (ready : Ready r v.capacity v.blobs.size)
    (settings : Settings cfg s.mem v.setup) : Invocation (target ctx) := by
  have ok := ready.usable 525080 288 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    pc := h.pc
    nativeImage := h.nativeImage
    baseAligned := h.baseAligned
    stackAligned := h.stackAligned
    stackRoom := h.stackRoom
    inputAligned := h.inputAligned
    outputAligned := by rw [h.dst];exact ok.aligned
    returnAligned := h.returnAligned
    inputExtent := h.inputExtent
    outputExtent := by rw [h.dst];exact ok.valid
    frameExtent := h.frameExtent
    imageExtent := h.imageExtent
    poolExtent := h.poolExtent
    point := by rw [h.src]; exact Differences.setup_valid (v := v) settings
    pool := h.pool
    pointsDisjoint := by rw [h.src,h.dst];exact fun q hit => h.separate q ⟨hit.1,ok.inside q hit.2⟩
    frameSource := h.frameSource
    frameDestination := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,ok.inside q hit.2⟩
    separation := h.separation
    nativeExecutable := h.nativeExecutable
    readable := h.readable
    writable := h.writable
    permissions := h.permissions }

#print axioms Site.child
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
