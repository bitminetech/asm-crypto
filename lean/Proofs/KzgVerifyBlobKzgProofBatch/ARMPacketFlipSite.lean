import Proofs.BlsG2Neg.ARM64Equal
import Proofs.KzgVerifyBlobKzgProofBatch.PacketNeg
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.ARM64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def siteCall (_ctx : Context) : Dispatch.Call := (1220,"crypto_bls_g2_neg",-32000)
def target (ctx : Context) := Dispatch.target ctx.profile (siteCall ctx) ctx.base
def link (ctx : Context) := Dispatch.link 4 (siteCall ctx) ctx.base

structure Site (ctx : Context) (r : Region) (cfg : Address) (s : State) : Prop where
  src : inputAddress s = setupAddress cfg
  dst : outputAddress s = (slot r 525080 288).base
  ret : s.readReg64 .lr = link ctx
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
  pc : s.pc = (target ctx)
  live : s.status = .Running
  wrapperImage : (Image.wrapper.program (target ctx)).CodeLoaded s.mem
  fpImage : (Image.callee.program (target ctx)).CodeLoaded s.mem
  inputValid : (pointRegion (inputAddress s)).Valid
  frameValid : (frameRegion s).Valid
  wrapperValid : (wrapperRegion (target ctx)).Valid
  fpValid : (fpCode (target ctx)).Valid
  modulusValid : (fpModulus (target ctx)).Valid
  stackAligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputAddress s).toNat % 8 = 0
  frameInput : (frameRegion s).Disjoint (pointRegion (inputAddress s))
  frameWrapper : (frameRegion s).Disjoint (wrapperRegion (target ctx))
  frameFp : (frameRegion s).Disjoint (fpCode (target ctx))
  frameModulus : (frameRegion s).Disjoint (fpModulus (target ctx))
  outputWrapper : (pointRegion (outputAddress s)).Disjoint (wrapperRegion (target ctx))
  outputFp : (pointRegion (outputAddress s)).Disjoint (fpCode (target ctx))
  outputModulus : (pointRegion (outputAddress s)).Disjoint (fpModulus (target ctx))
  readInput : ∀ p, (pointRegion (inputAddress s)).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (pointRegion (outputAddress s)).Contains p → s.mem.canWrite p 1 = true
  readFrame : ∀ p, (frameRegion s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (frameRegion s).Contains p → s.mem.canWrite p 1 = true
  readModulus : ∀ p, (fpModulus (target ctx)).Contains p → s.mem.canRead p 1 = true
  modulus : readWords s.mem (fpModulus (target ctx)).base = modulusWords
  permissions : ScopedPermissions (scope (target ctx) s) s.mem

variable {ctx : Context} {v : Input} {r : Region} {cfg : Address} {s t : State}

def Site.child (h : Site ctx r cfg s) (ready : Ready r v.capacity v.blobs.size)
    (settings : Settings cfg s.mem v.setup) : Invocation (target ctx) := by
  have ok := ready.usable 525080 288 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    wrapperImage := h.wrapperImage
    fpImage := h.fpImage
    inputValid := h.inputValid
    outputValid := by rw [h.dst];exact ok.valid
    frameValid := h.frameValid
    wrapperValid := h.wrapperValid
    fpValid := h.fpValid
    modulusValid := h.modulusValid
    stackAligned := h.stackAligned
    frameAligned := h.frameAligned
    returnAligned := h.returnAligned
    inputAligned := h.inputAligned
    outputAligned := by rw [h.dst];exact ok.aligned
    inputPoint := by rw [h.src]; exact Differences.setup_valid (v := v) settings
    pointsDisjoint := by rw [h.src,h.dst];exact fun q hit => h.separate q ⟨hit.1,ok.inside q hit.2⟩
    frameInput := h.frameInput
    frameOutput := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,ok.inside q hit.2⟩
    frameWrapper := h.frameWrapper
    frameFp := h.frameFp
    frameModulus := h.frameModulus
    outputWrapper := h.outputWrapper
    outputFp := h.outputFp
    outputModulus := h.outputModulus
    readInput := h.readInput
    writeOutput := h.writeOutput
    readFrame := h.readFrame
    writeFrame := h.writeFrame
    readModulus := h.readModulus
    modulus := h.modulus
    permissions := h.permissions }

#print axioms Site.child
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
