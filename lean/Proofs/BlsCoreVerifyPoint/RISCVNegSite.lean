import Proofs.KzgG1Fft.RISCVNegRun
import Proofs.BlsCoreVerifyPoint.RISCVMovePair

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsG2Uncompress.RISCV64 (poly_stable)

def negBase (base : Addr) :=
  base + BitVec.ofInt 64 CallSite.negate.delta

structure NegSite (base : Addr) (s : CPU) : Prop where
  wrapperLoaded : Crypto.Poly1305.RISCV64.loaded Crypto.BlsG1Neg.RISCV64Actual.image base s
  calleeLoaded : Crypto.Poly1305.RISCV64.loaded fpCode (calleeBase base) s
  baseAligned : base.toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  returnAligned : (s.reg 1#5).toNat % 2 = 0
  wrapperExtent : (wrapperRegion base).Valid
  fpCodeExtent : (fpCodeRegion base).Valid
  poolExtent : (poolRegion base).Valid
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords s (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  separation : ∀ p, (Crypto.BlsG1Neg.RISCV64Actual.scope base s).shared p → ¬(Crypto.BlsG1Neg.RISCV64Actual.scope base s).exclusive p
  wrapperExecutable : s.mem.canExec base (byteLength Crypto.BlsG1Neg.RISCV64Actual.image + 2) = true
  fpExecutable : s.mem.canExec (calleeBase base) (byteLength fpCode + 2) = true
  readable : ∀ p, (wholePoint (source s)).Contains p ∨ (frameRegion s).Contains p ∨ (poolRegion base).Contains p →
    s.mem.canRead p 1 = true
  writable : ∀ p, (Crypto.BlsG1Neg.RISCV64Actual.scope base s).exclusive p → s.mem.canWrite p 1 = true

structure KeyCopied (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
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

structure NegInput (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop where
  arrived : Arrived l msg base a s .negate
  checked : Checked l (wire l (memory a)) (memory s)
  key : readPoint (memory s) l.q = readPoint (memory a) l.point

theorem KeyCopied.launch (p : Entry l msg dst base a) (h : KeyCopied l msg base a s) :
    NegInput l msg base a (entered .negate base s) := by
  obtain ⟨landing,work,out⟩ := h.progress.arrive p .negate
  have v := p.inputs.space.layout
  refine ⟨landing,h.checked.keep v (work.sub (v.inside .signature)) out,?_⟩
  rw [keep_g1 (p := l.q) v.staged (work.sub v.staged_in)]
  exact h.key

def neg_call (p : Entry l msg dst base a) (h : NegInput l msg base a s)
    (u : NegSite (negBase base) s) : Crypto.BlsG1Neg.RISCV64Actual.Invocation (negBase base) := by
  have z := h.arrived.landing
  have v := p.inputs.space
  have src : s.reg 10#5 = l.q := z.actual.1
  have dst : s.reg 11#5 = l.neg := z.actual.2
  have sv : (wholePoint (s.reg 10#5)).Valid := by rw [src];exact v.layout.staged
  have dv : (wholePoint (s.reg 11#5)).Valid := by rw [dst];exact v.layout.slot .negative
  have sa : (s.reg 10#5).toNat % 8 = 0 := by rw [src];exact aligned_plus v.layout.workAligned (n := 584) (by decide)
  have da : (s.reg 11#5).toNat % 8 = 0 := by rw [dst];exact aligned_plus v.layout.workAligned (n := 440) (by decide)
  have sep : (wholePoint (s.reg 10#5)).Disjoint (wholePoint (s.reg 11#5)) := by
    rw [src,dst];exact v.layout.staged_apart
  have cap : 112 ≤ (stack a).depth := by change _ ≤ 3952;decide
  have st : frameRegion s = stackRegion (stack a).child 112 := by
    change stackRegion (s.reg 2#5) 112 = _
    rw [z.sp]
  have fv : (frameRegion s).Valid := by rw [st];exact Stack.child_valid v.room cap
  have fd : (frameRegion s).Disjoint (wholePoint (s.reg 11#5)) := by
    rw [dst,st];exact v.outside cap (v.layout.inside .negative)
  have key : BlsG1Neg.Valid (pointAt (memory s) (s.reg 10#5)) := by
    rw [Crypto.Kzg.G1Fft.RISCV64.Session.Neg.point,src,h.key]
    exact p.valid
  exact {
    cpu := s
    pc := z.pc
    wrapperLoaded := u.wrapperLoaded
    calleeLoaded := u.calleeLoaded
    baseAligned := u.baseAligned
    stackAligned := u.stackAligned
    inputAligned := sa
    outputAligned := da
    returnAligned := u.returnAligned
    inputExtent := sv
    outputExtent := dv
    frameExtent := fv
    wrapperExtent := u.wrapperExtent
    fpCodeExtent := u.fpCodeExtent
    poolExtent := u.poolExtent
    point := key
    pool := u.pool
    disjoint := sep
    frameDestination := fd
    separation := u.separation
    wrapperExecutable := u.wrapperExecutable
    fpExecutable := u.fpExecutable
    readable := u.readable
    writable := u.writable
  }

theorem neg_cpu (p : Entry l msg dst base a) (h : NegInput l msg base a s)
    (u : NegSite (negBase base) s) : (neg_call p h u).cpu = s := rfl

#print axioms Moved.key
#print axioms KeyCopied.launch
#print axioms neg_cpu

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
