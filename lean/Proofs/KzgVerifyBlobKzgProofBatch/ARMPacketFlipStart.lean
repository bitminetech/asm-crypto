import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFront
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


structure Accesses (ctx : Context) (r : Region) (cfg : Address) (s : State) : Prop where
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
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

structure Setup (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : State)
    extends PacketFront.Front ctx r cfg out .flip s where
  access : Accesses ctx r cfg cpu
  settings : Settings cfg cpu.mem v.setup

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t u : State} {a : Batch}

theorem Setup.site (h : Setup ctx v r cfg out s) : Site ctx r cfg h.cpu := by
  obtain ⟨_,pc,ret,src,arg,_,_,live⟩ := h.enter
  have g := h.access
  exact {
    src := src
    dst := arg
    ret := ret
    separate := g.separate
    away := g.away
    pc := pc
    live := live
    wrapperImage := g.wrapperImage
    fpImage := g.fpImage
    inputValid := g.inputValid
    frameValid := g.frameValid
    wrapperValid := g.wrapperValid
    fpValid := g.fpValid
    modulusValid := g.modulusValid
    stackAligned := g.stackAligned
    frameAligned := g.frameAligned
    returnAligned := g.returnAligned
    inputAligned := g.inputAligned
    frameInput := g.frameInput
    frameWrapper := g.frameWrapper
    frameFp := g.frameFp
    frameModulus := g.frameModulus
    outputWrapper := g.outputWrapper
    outputFp := g.outputFp
    outputModulus := g.outputModulus
    readInput := g.readInput
    writeOutput := g.writeOutput
    readFrame := g.readFrame
    writeFrame := g.writeFrame
    readModulus := g.readModulus
    modulus := g.modulus
    permissions := g.permissions }

structure Trace where
  front : Events
  body : Events

def Trace.steps (tr : Trace) := tr.front.length + tr.body.length

inductive Enter (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : State) :
    Trace → State → Prop where
  | mk {e u} (h : Setup ctx v r cfg out s) (run : Run ctx v r cfg h.cpu e u) :
    Enter ctx v r cfg out s ⟨PacketFront.headLog ctx .flip s,e⟩ u

theorem Enter.result {tr : Trace} (h : Enter ctx v r cfg out s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Copied v r s.mem a) :
    u.pc = link ctx ∧ u.sp = s.sp ∧
    Flipped v r u.mem a ∧ tr.steps ≤ 8 + 107 := by
  cases h with
  | mk setup run =>
    have pre := before.leading ready (Differences.Leading.all (x := 525080)
      ready (by have := ready.space;omega) setup.keeps) le_rfl (by have := ready.space;omega)
    obtain ⟨pos,stack,after,cost⟩ := run.result pre
    refine ⟨pos,?_,after,Nat.add_le_add (PacketFront.length ctx .flip s) cost⟩
    exact stack.trans setup.stack

theorem Setup.pair (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : s.sp = t.sp) :
    ∃ tr u z, Enter ctx v r cfg out s tr u ∧ Enter ctx v r cfg out t tr z := by
  obtain ⟨head,stack⟩ := h.toFront.pair g.toFront same
  obtain ⟨_,u,z,b,c⟩ := h.site.pair g.site ready stack h.settings g.settings
  refine ⟨_,u,z,.mk h b,?_⟩
  rw [head]
  exact .mk g c

#print axioms Setup.site
#print axioms Enter.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
