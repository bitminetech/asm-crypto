import Proofs.KzgG1Fft.ARMNegService
import Proofs.BlsCoreVerifyPoint.ARMMovePair

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

def negBase (base : Address) :=
  base + BitVec.ofInt 64 CallSite.negate.delta

structure NegSite (base : Address) (s : State) : Prop where
  wrapperImage : (routineImage Crypto.BlsG1Neg.ARM64Actual.image base).CodeLoaded s.mem
  childImage : (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (childBase base)).CodeLoaded s.mem
  wrapperValid : (wrapperRegion base).Valid
  childValid : (childRegion base).Valid
  modulusValid : (modulusRegion base).Valid
  stackAligned : s.spAligned = true
  frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  frameWrapper : (frameRegion s).Disjoint (wrapperRegion base)
  frameChild : (frameRegion s).Disjoint (childRegion base)
  frameModulus : (frameRegion s).Disjoint (modulusRegion base)
  outputWrapper : (wholePoint (s.readReg64 .x1)).Disjoint (wrapperRegion base)
  outputChild : (wholePoint (s.readReg64 .x1)).Disjoint (childRegion base)
  outputModulus : (wholePoint (s.readReg64 .x1)).Disjoint (modulusRegion base)
  readInput : ∀ p, (wholePoint (s.readReg64 .x0)).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (wholePoint (s.readReg64 .x1)).Contains p → s.mem.canWrite p 1 = true
  readFrame : ∀ p, (frameRegion s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (frameRegion s).Contains p → s.mem.canWrite p 1 = true
  readModulus : ∀ p, (modulusRegion base).Contains p → s.mem.canRead p 1 = true
  modulus : Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords s.mem (modulusRegion base).base = Crypto.BlsFpNeg.modulusWords

structure KeyCopied (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s CallSite.negate.start
  checked : Checked l (wire l (memory a)) (memory s)
  key : readPoint (memory s) l.q = readPoint (memory a) l.point

theorem Moved.key (p : Entry l msg dst base a) (h : Checked l (wire l (memory a)) (memory s))
    (i : Progress l msg base a s Chunk.key.start) (r : Moved l msg base a s t .key) :
    KeyCopied l msg base a t := by
  have memoryEq : memory t = copiedKey l (memory s) := r.contents
  refine ⟨r.progress,by rw [memoryEq];exact h.copy p.inputs.space.layout,?_⟩
  rw [memoryEq,copiedKey,key_copy]
  exact key_preserved p.inputs.space (i.effect p)

structure NegInput (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop where
  arrived : Arrived l msg base a s .negate
  checked : Checked l (wire l (memory a)) (memory s)
  key : readPoint (memory s) l.q = readPoint (memory a) l.point

theorem KeyCopied.launch (p : Entry l msg dst base a) (h : KeyCopied l msg base a s) :
    NegInput l msg base a (entered .negate s) := by
  obtain ⟨landing,work,out⟩ := h.progress.arrive p .negate
  have v := p.inputs.space.layout
  refine ⟨landing,h.checked.keep v (work.sub (v.inside .signature)) out,?_⟩
  rw [keep_g1 (p := l.q) v.staged (work.sub v.staged_in)]
  exact h.key

def neg_call (p : Entry l msg dst base a) (h : NegInput l msg base a s)
    (u : NegSite (negBase base) s) : Crypto.BlsG1Neg.ARM64Actual.Invocation (negBase base) := by
  have z := h.arrived.landing
  have v := p.inputs.space
  have src : s.readReg64 .x0 = l.q := z.actual.1
  have dst : s.readReg64 .x1 = l.neg := z.actual.2
  have sv : (wholePoint (s.readReg64 .x0)).Valid := by rw [src];exact v.layout.staged
  have dv : (wholePoint (s.readReg64 .x1)).Valid := by rw [dst];exact v.layout.slot .negative
  have sa : (s.readReg64 .x0).toNat % 8 = 0 := by rw [src];exact aligned_plus v.layout.workAligned (n := 584) (by decide)
  have da : (s.readReg64 .x1).toNat % 8 = 0 := by rw [dst];exact aligned_plus v.layout.workAligned (n := 440) (by decide)
  have sep : (wholePoint (s.readReg64 .x0)).Disjoint (wholePoint (s.readReg64 .x1)) := by
    rw [src,dst];exact v.layout.staged_apart
  have cap : 96 ≤ (stack a).depth := by change _ ≤ 3856;decide
  have st : frameRegion s = stackRegion (stack a).child 96 := by
    change stackRegion (s.sp) 96 = _
    rw [z.sp]
  have fv : (frameRegion s).Valid := by rw [st];exact Stack.child_valid v.room cap
  have fd : (frameRegion s).Disjoint (wholePoint (s.readReg64 .x1)) := by
    rw [dst,st];exact v.outside cap (v.layout.inside .negative)
  have key : BlsG1Neg.Valid (pointAt (memory s) (s.readReg64 .x0)) := by
    rw [Crypto.Kzg.G1Fft.ARM64.Session.Neg.point,src,h.key]
    exact p.valid
  have fs : (frameRegion s).Disjoint (wholePoint (s.readReg64 .x0)) := by
    rw [src,st];exact v.outside cap v.layout.staged_in
  exact {
    cpu := s
    pc := z.pc
    live := z.live
    wrapperImage := u.wrapperImage
    childImage := u.childImage
    inputValid := sv
    outputValid := dv
    frameValid := fv
    wrapperValid := u.wrapperValid
    childValid := u.childValid
    modulusValid := u.modulusValid
    stackAligned := u.stackAligned
    frameAligned := u.frameAligned
    returnAligned := u.returnAligned
    inputAligned := sa
    outputAligned := da
    inputPoint := key
    disjoint := sep
    frameInput := fs
    frameOutput := fd
    frameWrapper := u.frameWrapper
    frameChild := u.frameChild
    frameModulus := u.frameModulus
    outputWrapper := u.outputWrapper
    outputChild := u.outputChild
    outputModulus := u.outputModulus
    readInput := u.readInput
    writeOutput := u.writeOutput
    readFrame := u.readFrame
    writeFrame := u.writeFrame
    readModulus := u.readModulus
    modulus := u.modulus
  }

theorem neg_cpu (p : Entry l msg dst base a) (h : NegInput l msg base a s)
    (u : NegSite (negBase base) s) : (neg_call p h u).cpu = s := rfl

#print axioms Moved.key
#print axioms KeyCopied.launch
#print axioms neg_cpu

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
