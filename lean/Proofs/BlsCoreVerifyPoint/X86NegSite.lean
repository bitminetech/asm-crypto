import Proofs.KzgG1Fft.X86NegRun
import Proofs.BlsCoreVerifyPoint.X86MovePair

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

def negBase (fast : Bool) (base : Val) :=
  CallSite.negate.target fast base

structure NegSite (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  wrapperLoaded : Crypto.X86_64.FieldReplay.loaded (Crypto.BlsG1Neg.X86Profiles.image fast) base s
  childLoaded : Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase fast base) s
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  wrapperExtent : (wrapperRegion base).Valid
  childExtent : (childRegion fast base).Valid
  constantExtent : (constantRegion fast base).Valid
  constants : Crypto.BlsFpNeg.X86_64.Standard.memoryWords s (constantRegion fast base).base = Crypto.BlsFpNeg.modulusWords
  separation : ∀ p, (Crypto.BlsG1Neg.X86Profiles.scope fast base s).shared p → ¬(Crypto.BlsG1Neg.X86Profiles.scope fast base s).exclusive p
  permitsCode : ∀ p, (wrapperRegion base).Contains p ∨ (childRegion fast base).Contains p →
    canonical p = true ∧ auth.executable p
  permitsRead : ∀ p, (wholePoint (xSource s)).Contains p ∨ (returnRegion s).Contains p ∨
    (frameRegion s).Contains p ∨ (constantRegion fast base).Contains p →
    canonical p = true ∧ auth.readable p
  permitsWrite : ∀ p, (Crypto.BlsG1Neg.X86Profiles.scope fast base s).exclusive p → canonical p = true ∧ auth.writable p

structure KeyCopied (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s CallSite.negate.start
  checked : Checked l (wire l (memory a)) (memory s)
  key : readPoint (memory s) l.q = readPoint (memory a) l.point

theorem Moved.key (p : Entry l msg dst base fast auth a) (h : Checked l (wire l (memory a)) (memory s))
    (i : Progress l msg base a s Chunk.key.start) (r : Moved l msg base a s t .key) :
    KeyCopied l msg base a t := by
  have memoryEq : memory t = copiedKey l (memory s) := r.contents
  refine ⟨r.progress,by rw [memoryEq];exact h.copy p.inputs.space.layout,?_⟩
  rw [memoryEq,copiedKey,key_copy]
  exact key_preserved p.inputs.space (i.effect p)

structure NegInput (l : Layout) (msg : Input l.hash l.msg) (fast : Bool) (base : Val)
    (a s : Cpu) : Prop where
  arrived : Arrived l msg fast base a s .negate
  checked : Checked l (wire l (memory a)) (memory s)
  key : readPoint (memory s) l.q = readPoint (memory a) l.point

theorem KeyCopied.launch (p : Entry l msg dst base fast auth a) (h : KeyCopied l msg base a s) :
    NegInput l msg fast base a (entered fast .negate s) := by
  obtain ⟨landing,work,out⟩ := h.progress.arrive p .negate
  have v := p.inputs.space.layout
  refine ⟨landing,h.checked.keep v (work.sub (v.inside .signature)) out,?_⟩
  rw [keep_g1 (p := l.q) v.staged (work.sub v.staged_in)]
  exact h.key

def neg_call (p : Entry l msg dst base fast auth a) (h : NegInput l msg fast base a s)
    (u : NegSite fast (negBase fast base) auth s) : Crypto.BlsG1Neg.X86Profiles.Caller fast (negBase fast base) := by
  have z := h.arrived.landing
  have v := p.inputs.space
  have src : s.regs.get .rdi = l.q := z.actual.1
  have dst : s.regs.get .rsi = l.neg := z.actual.2
  have sv : (wholePoint (s.regs.get .rdi)).Valid := by rw [src];exact v.layout.staged
  have dv : (wholePoint (s.regs.get .rsi)).Valid := by rw [dst];exact v.layout.slot .negative
  have sa : (s.regs.get .rdi).toNat % 8 = 0 := by rw [src];exact aligned_plus v.layout.workAligned (n := 584) (by decide)
  have da : (s.regs.get .rsi).toNat % 8 = 0 := by rw [dst];exact aligned_plus v.layout.workAligned (n := 440) (by decide)
  have sep : (wholePoint (s.regs.get .rdi)).Disjoint (wholePoint (s.regs.get .rsi)) := by
    rw [src,dst];exact v.layout.staged_apart
  have cap : 64 ≤ (stack a).depth := by change _ ≤ 3688;decide
  have st : frameRegion s = stackRegion (stack a).child 64 := by
    change stackRegion (s.regs.get .rsp) 64 = _
    rw [z.sp]
  have fv : (frameRegion s).Valid := by rw [st];exact Stack.child_valid v.room cap
  have fd : (frameRegion s).Disjoint (wholePoint (s.regs.get .rsi)) := by
    rw [dst,st];exact v.outside cap (v.layout.inside .negative)
  have key : BlsG1Neg.Valid (pointAt (memory s) (s.regs.get .rdi)) := by
    rw [Crypto.Kzg.G1Fft.X86_64.Session.Neg.point,src,h.key]
    exact p.valid
  have ret : (returnRegion s).Valid := by
    rw [returnRegion,z.sp]
    change (stack a).returnSlot.Valid
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3688+8 ≤ 3768;decide)
  exact {
    cpu := s
    authority := auth
    pc := z.pc
    live := z.live
    wrapperLoaded := u.wrapperLoaded
    childLoaded := u.childLoaded
    stackAligned := u.stackAligned
    returnCanonical := u.returnCanonical
    sourceAligned := sa
    destinationAligned := da
    sourceExtent := sv
    destinationExtent := dv
    frameExtent := fv
    returnExtent := ret
    wrapperExtent := u.wrapperExtent
    childExtent := u.childExtent
    constantExtent := u.constantExtent
    point := key
    constants := u.constants
    disjoint := sep
    frameDestination := fd
    separation := u.separation
    permitsCode := u.permitsCode
    permitsRead := u.permitsRead
    permitsWrite := u.permitsWrite
  }

theorem neg_cpu (p : Entry l msg dst base fast auth a) (h : NegInput l msg fast base a s)
    (u : NegSite fast (negBase fast base) auth s) : (neg_call p h u).cpu = s := rfl

#print axioms Moved.key
#print axioms KeyCopied.launch
#print axioms neg_cpu

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
