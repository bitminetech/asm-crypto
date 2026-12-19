import Proofs.BlsHashToG2Point.X86Serial
import Proofs.BlsCoreVerifyPoint.X86NegRoute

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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.X86_64 (Context rd wr)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsHashToG2Point.X86_64.Stages (Supply HashImage Initial Inputs ReturnSlot callerLink)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {top : Val} {ctx : Context} {g : Grant l.hash ctx top}

def hashBase (fast : Bool) (base : Val) :=
  CallSite.hash.target fast base

structure HashInput (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  arrived : Arrived l msg hasADX base a s .hash
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Negated.arrive (p : Entry l msg dst base hasADX auth a) (h : Negated l msg base a s) :
    HashInput l msg base a (entered hasADX .hash s) := by
  obtain ⟨z,work,out⟩ := h.progress.arrive p .hash
  have v := p.inputs.space.layout
  exact ⟨z,h.ready.keep v (work.sub (v.inside .signature)) (work.sub (v.inside .negative)) out⟩

theorem HashInput.inputs (p : Entry l msg dst base hasADX auth a) (h : HashInput l msg base a s) :
    Inputs l.hash msg dst s := by
  have v := p.inputs.space
  have z := h.arrived.landing
  have enc := p.data.keep p.inputs (p.effect.trans h.arrived.trail.toEffect)
  have cap : 2808 ≤ (stack a).depth := by change _ ≤ 3688;decide
  refine ⟨?_,z.actual.1,z.actual.2.1.trans p.literal.symm,z.actual.2.2.1,z.actual.2.2.2,
    ?_,?_,enc.message,enc.tag⟩
  · rw [z.sp]
    exact ⟨v.layout.hash,cap.trans (Stack.available v.room),v.outside cap v.layout.area_in,
      v.outside cap (v.layout.inside .hash)⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.message.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.tag.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩

structure HashSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST) (base : Val)
    (auth : Authority) (g : Grant l.hash ctx top) (a : Cpu) : Prop where
  topEq : top = savedAt (a.regs.get .rsp) 56
  hashBase : ctx.base = Crypto.BlsHashToG2Point.X86_64.CallSite.xmd.target hasADX base
  msgGrant : msg.Grant ctx.sc top 592
  dstGrant : dst.Grant ctx.sc top 592
  hashFrame : ∀ p, ctx.sc.exclusive p → l.hash.work.Contains p ∨ (stackRegion top 2752).Contains p

  dir : a.flags.df = false
  save : ∀ i < 6, ∀ p, DataByte ⟨true,a.regs.get .rsp - BitVec.ofNat 64 (8*(i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false,top + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  lengthWrite : ∀ p, DataByte (wr l.hash.work.base) p → canonical p = true ∧ auth.writable p
  outputWrite : ∀ p, DataByte (wr (l.hash.work.base+8)) p → canonical p = true ∧ auth.writable p
  msgRead : ∀ p, DataByte (rd (msg.region.base+16)) p → canonical p = true ∧ auth.readable p
  dstRead : ∀ p, DataByte (rd (dst.region.base+16)) p → canonical p = true ∧ auth.readable p
  scratchWrite : ∀ p, DataByte (wr (l.hash.work.base+1704)) p → canonical p = true ∧ auth.writable p
  supply : ∀ s, Footprint l.hash (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0 → Supply l.hash base top auth s
  hash : ∀ s, Footprint l.hash (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0 → s.rip = ctx.base → s.regs.get .rsp = (top - 8#64) →
    s.mem.readSize .q (s.regs.get .rsp) = base + 68#64 → HashImage g s
  resume : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

theorem HashInput.initial (p : Entry l msg dst base hasADX auth a) (h : HashInput l msg base a s)
    (r : HashSite l msg dst (hashBase hasADX base) auth g s) : Initial (hashBase hasADX base) auth g msg dst s := by
  exact { r with inputs := h.inputs p, pc := h.arrived.landing.pc, live := h.arrived.landing.live }

theorem HashInput.link (p : Entry l msg dst base hasADX auth a) (h : HashInput l msg base a s)
    (r : HashSite l msg dst (hashBase hasADX base) auth g s) : ReturnSlot l.hash s := by
  have v := p.inputs.space
  have z := h.arrived.landing
  have cap : 2808 ≤ (stack a).depth := by change _ ≤ 3688;decide
  have place : callerLink s = (stack a).returnSlot := by rw [callerLink,z.sp];rfl
  refine ⟨?_,?_,?_,?_,r.resume⟩
  · rw [place,← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3688+8 ≤ 3768;decide)
  · rw [place]
    exact fun u hit => v.work u ⟨Stack.link_in v.room u hit.2,v.layout.area_in u hit.1⟩
  · rw [place]
    exact fun u hit => v.work u ⟨Stack.link_in v.room u hit.2,v.layout.inside .hash u hit.1⟩
  · rw [place,z.sp];exact Stack.child_link v.room cap

#print axioms Negated.arrive
#print axioms HashInput.inputs
#print axioms HashInput.initial
#print axioms HashInput.link

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
