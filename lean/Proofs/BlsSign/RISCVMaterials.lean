import Proofs.BlsSign.RISCVWorker

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point (Footprint savedAt Phase)
open BlsHashToG2Point.RISCV64 (Grant)

variable {callee top : Address} {c : Context} {g : Grant l.child c top}
variable {sc : BorrowScope}

/-- The worker may replace its workspace and stack. Installation and access
    grants must be stable under arbitrary contents of these regions. -/
structure Materials (l : Layout) (base : Address) (sc : BorrowScope) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) (a : CPU) : Prop where
  stack : top = savedAt (savedAt (a.reg 2) 144) 112
  hashBase : c.base = base + BitVec.ofInt 64 BlsHashToG2Point.RISCV64.CallSite.xmd.delta
  msgGrant : msg.Grant c.sc top 592
  dstRead : (Access.read (dst.region.base+16) .double).permitted a.mem = true
  dstGrant : dst.Grant c.sc top 592
  hashFrame : ∀ p, c.sc.exclusive p → l.child.work.Contains p ∨ (stackRegion top 2976).Contains p

  save : ∀ slot ∈ frameSlots,
    (Access.write (top + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read (top + savedOffset 0 slot) .double).permitted a.mem = true
  lengthWrite : (Access.write l.child.work.base .double).permitted a.mem = true
  outputWrite : (Access.write (l.child.work.base+8) .double).permitted a.mem = true
  scratchWrite : (Access.write (l.child.work.base+1704) .double).permitted a.mem = true
  supply : ∀ s, View l a s → BlsHashToG2Point.RISCV64.Stages.Supply l.child base top sc s
  hash : ∀ s, View l a s → s.pc = c.base → s.reg 2 = top →
    s.reg 1 = base + 78#64 → BlsHashToG2Point.RISCV64.Stages.HashImage g s

theorem Worker.view (w : Worker l msg dst a t) (room : Space l (a.reg 2) 3232)
    (fits : l.fits) {i : Phase} (f : Footprint l.child (t.reg 2) 3088 t.mem s.mem i) :
    View l a s := by
  have h := Hashed.from_worker room.valid fits f
  rw [w.stack] at h
  have out := Hashed.compose room (by decide : 144 + 3088 ≤ 3232) w.frame h
  exact ⟨out.access,fun q z _ k => out.frame q z k⟩

theorem Worker.initial (w : Worker l msg dst a t) (fits : l.fits)
    (p : Entry l msg dst base a)
    (env : Materials l callee sc g msg dst a)
    (pc : t.pc = callee) :
    BlsHashToG2Point.RISCV64.Stages.Initial callee sc g msg dst t := by
  have eq : top = savedAt (t.reg 2) 112 := by rw [w.stack];exact env.stack
  have view := fun (s : CPU) (f : Footprint l.child (t.reg 2) 3088 t.mem s.mem .field0) =>
    w.view p.inputs.room fits f
  refine ⟨w.inputs,eq,pc,env.hashBase,env.msgGrant,env.dstGrant,env.hashFrame,
    ?_,?_,?_,?_,?_,?_,?_,fun s f => env.supply s (view s f),fun s f => env.hash s (view s f)⟩
  · have e : reservedStack t 0 = top := eq.symm
    rw [e]
    exact fun slot hit => retained_access w.frame.access _ (env.save slot hit)
  · exact fun slot hit => retained_access w.frame.access _ (env.restore slot hit)
  · exact retained_access w.frame.access _ env.lengthWrite
  · exact retained_access w.frame.access _ env.outputWrite
  · exact retained_access w.frame.access _ p.msgRead
  · exact retained_access w.frame.access _ env.dstRead
  · exact retained_access w.frame.access _ env.scratchWrite

#print axioms Worker.view
#print axioms Worker.initial

end Crypto.BlsSign.RISCV64.Stages
