import Proofs.BlsSign.X86Worker

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point (Footprint savedAt Phase)
open BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
open Crypto.BlsXmd.X86_64 (wr)
variable [FeatureProfile]

variable {callee top : Address} {c : Context} {g : Grant l.child c top}

/-- The worker may replace its workspace and stack. Installation and access
    grants must be stable under arbitrary contents of these regions. -/
structure Materials (l : Layout) (base : Address) (auth : Authority) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) (a : Cpu) : Prop where
  stack : top = savedAt (savedAt (a.regs.get .rsp) 96) 56
  hashBase : c.base = BlsHashToG2Point.X86_64.CallSite.xmd.target hasADX base
  msgGrant : msg.Grant c.sc top 592
  dstRead : ∀ p, DataByte (rd (dst.region.base+16#64)) p → canonical p = true ∧ auth.readable p
  dstGrant : dst.Grant c.sc top 592
  hashFrame : ∀ p, c.sc.exclusive p → l.child.work.Contains p ∨ (stackRegion top 2752).Contains p

  save : ∀ i < 6, ∀ p, DataByte ⟨true,savedAt (a.regs.get .rsp) 96 - BitVec.ofNat 64 (8*(i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false,top + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  lengthWrite : ∀ p, DataByte (wr l.child.work.base) p → canonical p = true ∧ auth.writable p
  outputWrite : ∀ p, DataByte (wr (l.child.work.base+8)) p → canonical p = true ∧ auth.writable p
  scratchWrite : ∀ p, DataByte (wr (l.child.work.base+1704)) p → canonical p = true ∧ auth.writable p
  supply : ∀ s, View l a s → BlsHashToG2Point.X86_64.Stages.Supply l.child base top auth s
  hash : ∀ s, View l a s → s.rip = c.base → s.regs.get .rsp = (top - 8#64) →
    s.mem.readSize .q (s.regs.get .rsp) = base + 68#64 → BlsHashToG2Point.X86_64.Stages.HashImage g s

omit [FeatureProfile] in
theorem Worker.view (w : Worker l msg dst a t) (room : Space l (a.regs.get .rsp) 2904)
    (fits : l.fits) {i : Phase} (f : Footprint l.child (t.regs.get .rsp) 2808 (byteView t.mem) (byteView s.mem) i) :
    View l a s := by
  have h := Hashed.from_worker room.valid fits f
  rw [w.stack] at h
  have out := Hashed.compose room (by decide : 96 + 2808 ≤ 2904) w.frame h
  exact ⟨out.access,fun q z _ k => out.frame q z k⟩

theorem Worker.initial (w : Worker l msg dst a t) (fits : l.fits)
    (p : Entry l msg dst base hasADX ra a)
    (env : Materials l callee ra g msg dst a)
    (pc : t.rip = callee) (live : t.ms = none) (df : t.flags.df = false) :
    BlsHashToG2Point.X86_64.Stages.Initial callee ra g msg dst t := by
  have eq : top = savedAt (t.regs.get .rsp) 56 := by rw [w.stack];exact env.stack
  have view := fun (s : Cpu) (f : Footprint l.child (t.regs.get .rsp) 2808 (byteView t.mem) (byteView s.mem) .field0) =>
    w.view p.inputs.room fits f
  refine ⟨w.inputs,eq,pc,env.hashBase,env.msgGrant,env.dstGrant,env.hashFrame,
    live,df,?_,env.restore,env.lengthWrite,env.outputWrite,p.msgRead,env.dstRead,env.scratchWrite,
    fun s f => env.supply s (view s f),fun s f => env.hash s (view s f)⟩
  rw [w.stack]
  exact env.save

#print axioms Worker.view
#print axioms Worker.initial

end Crypto.BlsSign.X86_64.Stages
