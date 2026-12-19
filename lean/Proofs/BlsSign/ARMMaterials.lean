import Proofs.BlsSign.ARMWorker

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point (Footprint savedAt Phase)
open BlsHashToG2Point.ARM64 (Grant)

variable {callee top : Address} {c : Context} {g : Grant l.child c top}

/-- The worker may replace its workspace and stack. Installation and access
    grants must be stable under arbitrary contents of these regions. -/
structure Materials (l : Layout) (base : Address) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) (a : Arm64.State) : Prop where
  stack : top = savedAt (savedAt a.sp 128) 96
  hashBase : c.base = base + BitVec.ofInt 64 BlsHashToG2Point.ARM64.CallSite.xmd.delta
  msgGrant : msg.Grant c.sc top 512
  dstRead : a.mem.canRead (dst.region.base+16#64) 8 = true
  dstGrant : dst.Grant c.sc top 512
  hashFrame : ∀ p, c.sc.exclusive p → l.child.work.Contains p ∨ (stackRegion top 2912).Contains p

  save : ∀ i : Fin 12, a.mem.canWrite (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  restore : ∀ i : Fin 12, a.mem.canRead (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  lengthWrite : a.mem.canWrite l.child.work.base 8 = true
  outputWrite : a.mem.canWrite (l.child.work.base+8#64) 8 = true
  scratchWrite : a.mem.canWrite (l.child.work.base+1704#64) 8 = true
  supply : ∀ s, View l a s → BlsHashToG2Point.ARM64.Stages.Supply l.child base top s
  hash : ∀ s, View l a s → s.pc = c.base → s.sp = top →
    s.readReg64 .lr = base + 80#64 → BlsHashToG2Point.ARM64.Stages.HashImage g s

theorem Worker.view (w : Worker l msg dst a t) (room : Space l a.sp 3136)
    (fits : l.fits) {i : Phase} (f : Footprint l.child t.sp 3008 t.mem s.mem i) :
    View l a s := by
  have h := Hashed.from_worker room.valid fits f
  rw [w.stack] at h
  have out := Hashed.compose room (by decide : 128 + 3008 ≤ 3136) w.frame h
  exact ⟨out.access,fun q z _ k => out.frame q z k⟩

theorem Worker.initial (w : Worker l msg dst a t) (fits : l.fits)
    (p : Entry l msg dst base a)
    (env : Materials l callee g msg dst a)
    (pc : t.pc = callee) (live : t.status = .Running) :
    BlsHashToG2Point.ARM64.Stages.Initial callee g msg dst t := by
  have eq : top = savedAt t.sp 96 := by rw [w.stack];exact env.stack
  have view := fun (s : Arm64.State) (f : Footprint l.child t.sp 3008 t.mem s.mem .field0) =>
    w.view p.inputs.room fits f
  refine ⟨w.inputs,eq,pc,env.hashBase,env.msgGrant,env.dstGrant,env.hashFrame,
    live,?_,?_,?_,?_,?_,?_,?_,?_,fun s f => env.supply s (view s f),fun s f => env.hash s (view s f)⟩
  · rw [State.spAligned,w.stack,savedAt,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq p.aligned) (by decide)]
    decide
  · intro i
    rw [BlsHashToG2Point.ARM64.Stages.retained_write_all w.frame.access]
    exact env.save i
  · exact fun i => w.frame.access.reads _ _ (env.restore i)
  · rw [BlsHashToG2Point.ARM64.Stages.retained_write_all w.frame.access]; exact env.lengthWrite
  · rw [BlsHashToG2Point.ARM64.Stages.retained_write_all w.frame.access]; exact env.outputWrite
  · exact w.frame.access.reads _ _ p.msgRead
  · exact w.frame.access.reads _ _ env.dstRead
  · rw [BlsHashToG2Point.ARM64.Stages.retained_write_all w.frame.access]; exact env.scratchWrite

#print axioms Worker.view
#print axioms Worker.initial

end Crypto.BlsSign.ARM64.Stages
