import Proofs.BlsG2Neg.X86Equal
import Proofs.KzgVerifyBlobKzgProofBatch.PacketNeg
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.X86_64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def siteCall (ctx : Context) : Dispatch.Call := (1751,"crypto_bls_g2_neg",if ctx.adx then 17936 else 18048)
def target (ctx : Context) := Dispatch.target ctx.profile (siteCall ctx) ctx.base
def link (ctx : Context) := Dispatch.link 5 (siteCall ctx) ctx.base

structure Site (ctx : Context) (r : Region) (cfg : Address) (s : Cpu) : Prop where
  src : source s = setupAddress cfg
  dst : destination s = (slot r 525080 288).base
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
  pc : s.rip = (target ctx)
  live : s.ms = none
  loadedImage : ∀ r : Crypto.BlsG2Neg.X86_64.Image, loaded r.bytes (r.address (target ctx)) s
  stackAligned : (stack s).toNat % 16 = 8
  stackRoom : 128 ≤ (stack s).toNat
  returnCanonical : canonical (s.mem.readSize .q (stack s)) = true
  sourceAligned : (source s).toNat % 8 = 0
  sourceExtent : (pointRegion (source s)).Valid
  frameExtent : (frameRegion s).Valid
  returnExtent : (returnRegion s).Valid
  codeExtent : ∀ r, (codeRegion (target ctx) r).Valid
  fpModulusExtent : (fpModulus (target ctx)).Valid
  constants : Crypto.BlsFpNeg.X86_64.memoryWords s (fpModulus (target ctx)).base = Crypto.BlsFpNeg.modulusWords
  frameSource : (frameRegion s).Disjoint (pointRegion (source s))
  separation : ∀ p, (scope (target ctx) s).shared p → ¬(scope (target ctx) s).exclusive p
  callerCode : ∀ p, (∃ r, (codeRegion (target ctx) r).Contains p) → canonical p = true ∧ ctx.auth.executable p
  callerRead : ∀ p, (pointRegion (source s)).Contains p ∨ (returnRegion s).Contains p ∨
    (frameRegion s).Contains p ∨ (fpModulus (target ctx)).Contains p →
    canonical p = true ∧ ctx.auth.readable p
  callerWrite : ∀ p, (scope (target ctx) s).exclusive p → canonical p = true ∧ ctx.auth.writable p

variable {ctx : Context} {v : Input} {r : Region} {cfg : Address} {s t : Cpu}

def Site.child (h : Site ctx r cfg s) (ready : Ready r v.capacity v.blobs.size)
    (settings : Settings cfg (byteView s.mem) v.setup) : Invocation (target ctx) := by
  have ok := ready.usable 525080 288 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    callerAuthority := ctx.auth
    pc := h.pc
    live := h.live
    loadedImage := h.loadedImage
    stackAligned := h.stackAligned
    stackRoom := h.stackRoom
    returnCanonical := h.returnCanonical
    sourceAligned := h.sourceAligned
    destinationAligned := by rw [h.dst];exact ok.aligned
    sourceExtent := h.sourceExtent
    destinationExtent := by rw [h.dst];exact ok.valid
    frameExtent := h.frameExtent
    returnExtent := h.returnExtent
    codeExtent := h.codeExtent
    fpModulusExtent := h.fpModulusExtent
    point := by rw [h.src]; exact Differences.setup_valid (v := v) settings
    constants := h.constants
    pointsDisjoint := by rw [h.src,h.dst];exact fun q hit => h.separate q ⟨hit.1,ok.inside q hit.2⟩
    frameSource := h.frameSource
    frameDestination := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,ok.inside q hit.2⟩
    separation := h.separation
    callerCode := h.callerCode
    callerRead := h.callerRead
    callerWrite := h.callerWrite }

#print axioms Site.child
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
