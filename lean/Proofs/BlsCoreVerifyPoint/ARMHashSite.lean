import Proofs.BlsHashToG2Point.ARMSerial
import Proofs.BlsCoreVerifyPoint.ARMNegRoute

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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

def hashBase (base : Address) :=
  base + BitVec.ofInt 64 CallSite.hash.delta

structure HashInput (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  arrived : Arrived l msg base a s .hash
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Negated.arrive (p : Entry l msg dst base a) (h : Negated l msg base a s) :
    HashInput l msg base a (entered .hash s) := by
  obtain ⟨z,work,out⟩ := h.progress.arrive p .hash
  have v := p.inputs.space.layout
  exact ⟨z,h.ready.keep v (work.sub (v.inside .signature)) (work.sub (v.inside .negative)) out⟩

theorem HashInput.inputs (p : Entry l msg dst base a) (h : HashInput l msg base a s) :
    Inputs l.hash msg dst s := by
  have v := p.inputs.space
  have z := h.arrived.landing
  have enc := p.data.keep p.inputs (p.effect.trans h.arrived.trail.toEffect)
  have cap : 3008 ≤ (stack a).depth := by change _ ≤ 3856;decide
  refine ⟨?_,z.actual.1,z.actual.2.1.trans p.literal.symm,z.actual.2.2.1,z.actual.2.2.2,
    ?_,?_,enc.message,enc.tag⟩
  · rw [z.sp]
    exact ⟨v.layout.hash,cap.trans (Stack.available v.room),v.outside cap v.layout.area_in,
      v.outside cap (v.layout.inside .hash)⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.message.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.tag.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩

structure HashSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST) (base : Address)
    (g : Grant l.hash ctx top) (a : State) : Prop where
  topEq : top = savedAt (a.sp) 96
  hashBase : ctx.base = base + BitVec.ofInt 64 Crypto.BlsHashToG2Point.ARM64.CallSite.xmd.delta
  msgGrant : msg.Grant ctx.sc top 512
  dstGrant : dst.Grant ctx.sc top 512
  hashFrame : ∀ p, ctx.sc.exclusive p → l.hash.work.Contains p ∨ (stackRegion top 2912).Contains p

  aligned : a.spAligned = true
  save : ∀ i : Fin 12, a.mem.canWrite (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  restore : ∀ i : Fin 12, a.mem.canRead (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  lengthWrite : a.mem.canWrite l.hash.work.base 8 = true
  outputWrite : a.mem.canWrite (l.hash.work.base+8#64) 8 = true
  msgRead : a.mem.canRead (msg.region.base+16#64) 8 = true
  dstRead : a.mem.canRead (dst.region.base+16#64) 8 = true
  scratchWrite : a.mem.canWrite (l.hash.work.base+1704#64) 8 = true
  supply : ∀ s, Footprint l.hash (a.sp) 3008 a.mem s.mem .field0 → Supply l.hash base top s
  hash : ∀ s, Footprint l.hash (a.sp) 3008 a.mem s.mem .field0 → s.pc = ctx.base → s.sp = top →
    s.readReg64 .lr = base + 80#64 → HashImage g s

theorem HashInput.initial (p : Entry l msg dst base a) (h : HashInput l msg base a s)
    (r : HashSite l msg dst (hashBase base) g s) : Initial (hashBase base) g msg dst s := by
  exact { r with inputs := h.inputs p, pc := h.arrived.landing.pc, live := h.arrived.landing.live }

#print axioms Negated.arrive
#print axioms HashInput.inputs
#print axioms HashInput.initial

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
