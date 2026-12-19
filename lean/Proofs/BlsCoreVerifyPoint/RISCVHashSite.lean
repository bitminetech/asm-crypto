import Proofs.BlsHashToG2Point.RISCVSerial
import Proofs.BlsCoreVerifyPoint.RISCVNegRoute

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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

def hashBase (base : Addr) :=
  base + BitVec.ofInt 64 CallSite.hash.delta

structure HashInput (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  arrived : Arrived l msg base a s .hash
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Negated.arrive (p : Entry l msg dst base a) (h : Negated l msg base a s) :
    HashInput l msg base a (entered .hash base s) := by
  obtain ⟨z,work,out⟩ := h.progress.arrive p .hash
  have v := p.inputs.space.layout
  exact ⟨z,h.ready.keep v (work.sub (v.inside .signature)) (work.sub (v.inside .negative)) out⟩

theorem HashInput.inputs (p : Entry l msg dst base a) (h : HashInput l msg base a s) :
    Inputs l.hash msg dst s := by
  have v := p.inputs.space
  have z := h.arrived.landing
  have enc := p.data.keep p.inputs (p.effect.trans h.arrived.trail.toEffect)
  have cap : 3088 ≤ (stack a).depth := by change _ ≤ 3952;decide
  refine ⟨?_,z.actual.1,z.actual.2.1.trans p.literal.symm,z.actual.2.2.1,z.actual.2.2.2,
    ?_,?_,enc.message,enc.tag⟩
  · change BlsHashToG2Point.Room l.hash (s.reg 2#5) 3088
    rw [z.sp]
    exact ⟨v.layout.hash,cap.trans (Stack.available v.room),v.outside cap v.layout.area_in,
      v.outside cap (v.layout.inside .hash)⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.message.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩
  · apply BlsMillerLoop.flip
    exact fun u hit => p.inputs.tag.stack u ⟨Stack.child_in v.room cap u (z.sp ▸ hit.1),hit.2⟩

structure HashSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST) (base : Addr)
    (sc : BorrowScope) (g : Grant l.hash ctx top) (a : CPU) : Prop where
  topEq : top = savedAt (a.reg 2) 112
  hashBase : ctx.base = base + BitVec.ofInt 64 Crypto.BlsHashToG2Point.RISCV64.CallSite.xmd.delta
  msgGrant : msg.Grant ctx.sc top 592
  dstGrant : dst.Grant ctx.sc top 592
  hashFrame : ∀ p, ctx.sc.exclusive p → l.hash.work.Contains p ∨ (stackRegion top 2976).Contains p

  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read (top + savedOffset 0 slot) .double).permitted a.mem = true
  lengthWrite : (Access.write l.hash.work.base .double).permitted a.mem = true
  outputWrite : (Access.write (l.hash.work.base+8) .double).permitted a.mem = true
  msgRead : (Access.read (msg.region.base+16) .double).permitted a.mem = true
  dstRead : (Access.read (dst.region.base+16) .double).permitted a.mem = true
  scratchWrite : (Access.write (l.hash.work.base+1704) .double).permitted a.mem = true
  supply : ∀ s, Footprint l.hash (a.reg 2) 3088 a.mem s.mem .field0 → Supply l.hash base top sc s
  hash : ∀ s, Footprint l.hash (a.reg 2) 3088 a.mem s.mem .field0 → s.pc = ctx.base → s.reg 2 = top →
    s.reg 1 = base + 78#64 → HashImage g s
  resume : a.reg 1 &&& ~~~(1#64) = a.reg 1

theorem HashInput.initial (p : Entry l msg dst base a) (h : HashInput l msg base a s)
    (r : HashSite l msg dst (hashBase base) sc g s) : Initial (hashBase base) sc g msg dst s := by
  exact { r with inputs := h.inputs p, pc := h.arrived.landing.pc }

#print axioms Negated.arrive
#print axioms HashInput.inputs
#print axioms HashInput.initial

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
