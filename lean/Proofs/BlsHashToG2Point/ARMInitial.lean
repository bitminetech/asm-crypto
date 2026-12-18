import Proofs.BlsHashToG2Point.ARMSaved

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

theorem retained_write_all {m n : Arm64.Memory} (r : Retained m n) (p : BitVec 64) (k : Nat) :
    n.canWrite p k = m.canWrite p k := by
  unfold Arm64.Memory.canWrite
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm,r.perms,ih]

variable {l : Layout} {top : BitVec 64} {c : Context}

structure Initial (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a : Arm64.State) : Prop where
  inputs : Inputs l msg dst a
  topEq : top = savedAt (a.sp) 96
  pc : a.pc = base
  hashBase : c.base = base + BitVec.ofInt 64 CallSite.xmd.delta
  msgGrant : msg.Grant c.sc top 512
  dstGrant : dst.Grant c.sc top 512
  hashFrame : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2912).Contains p

  live : a.status = .Running
  aligned : a.spAligned = true
  save : ∀ i : Fin 12, a.mem.canWrite (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  restore : ∀ i : Fin 12, a.mem.canRead (top + BitVec.ofNat 64 (8 * i.val)) 8 = true
  lengthWrite : a.mem.canWrite l.work.base 8 = true
  outputWrite : a.mem.canWrite (l.work.base+8#64) 8 = true
  msgRead : a.mem.canRead (msg.region.base+16#64) 8 = true
  dstRead : a.mem.canRead (dst.region.base+16#64) 8 = true
  scratchWrite : a.mem.canWrite (l.work.base+1704#64) 8 = true
  supply : ∀ s, Footprint l (a.sp) 3008 a.mem s.mem .field0 → Supply l base top s
  hash : ∀ s, Footprint l (a.sp) 3008 a.mem s.mem .field0 → s.pc = c.base → s.sp = top →
    s.readReg64 .lr = base + 80#64 → HashImage g s

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

theorem Initial.ready (p : Initial base g msg dst a) (f : Footprint l (a.sp) 3008 a.mem s.mem .field0) (live : s.status = .Running) :
    ReadyToBranch base s := (p.supply s f).ready (i := .field0) (Footprint.start _) live

theorem Initial.header (p : Initial base g msg dst a) (h : CaptureFacts a s) : Wrapper.HeaderAccess s := by
  have msg := h.msg.trans p.inputs.message
  have dst := h.dst.trans p.inputs.domain
  have work := h.work.trans p.inputs.work
  have keep := (saved_frame p.inputs.room h).access
  constructor
  · rw [retained_write_all keep,work];exact p.lengthWrite
  · rw [retained_write_all keep,work];exact p.outputWrite
  · apply keep.reads; rw [msg];exact p.msgRead
  · apply keep.reads; rw [dst];exact p.dstRead
  · rw [retained_write_all keep,work];exact p.scratchWrite

#print axioms retained_write_all
#print axioms Initial.ready
#print axioms Initial.header

end Crypto.BlsHashToG2Point.ARM64.Stages
