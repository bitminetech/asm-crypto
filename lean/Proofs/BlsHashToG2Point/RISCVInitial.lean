import Proofs.BlsHashToG2Point.RISCVSaved

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

theorem retained_write_all {m n : Arm64.Memory} (r : Retained m n) (p : BitVec 64) (k : Nat) :
    n.canWrite p k = m.canWrite p k := by
  unfold Arm64.Memory.canWrite
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm,r.perms,ih]

theorem retained_access {m n : Arm64.Memory} (r : Retained m n) (a : Access)
    (h : a.permitted m = true) : a.permitted n = true := by
  cases a with
  | read p w =>
    simp only [Access.permitted,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,r.reads p _ h.2⟩
  | write p w =>
    rw [Access.permitted,retained_write_all r]
    exact h
  | fetch p n =>
    rw [Access.permitted,Arm64.Memory.canExec,
      Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun r.perms)]
    exact h

variable {l : Layout} {top : BitVec 64} {c : Context}

structure Initial (base : BitVec 64) (sc : BorrowScope) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a : CPU) : Prop where
  inputs : Inputs l msg dst a
  topEq : top = savedAt (a.reg 2) 112
  pc : a.pc = base
  hashBase : c.base = base + BitVec.ofInt 64 CallSite.xmd.delta
  msgGrant : msg.Grant c.sc top 592
  dstGrant : dst.Grant c.sc top 592
  hashFrame : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2976).Contains p

  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read (top + savedOffset 0 slot) .double).permitted a.mem = true
  lengthWrite : (Access.write l.work.base .double).permitted a.mem = true
  outputWrite : (Access.write (l.work.base+8) .double).permitted a.mem = true
  msgRead : (Access.read (msg.region.base+16) .double).permitted a.mem = true
  dstRead : (Access.read (dst.region.base+16) .double).permitted a.mem = true
  scratchWrite : (Access.write (l.work.base+1704) .double).permitted a.mem = true
  supply : ∀ s, Footprint l (a.reg 2) 3088 a.mem s.mem .field0 → Supply l base top sc s
  hash : ∀ s, Footprint l (a.reg 2) 3088 a.mem s.mem .field0 → s.pc = c.base → s.reg 2 = top →
    s.reg 1 = base + 78#64 → HashImage g s

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}

theorem Initial.ready (p : Initial base sc g msg dst a) (f : Footprint l (a.reg 2) 3088 a.mem s.mem .field0) :
    ReadyToBranch base s := (p.supply s f).ready (i := .field0) (Footprint.start _)

theorem Initial.header (p : Initial base sc g msg dst a) (h : Captured a s) : Wrapper.HeaderAccess s := by
  have msg := h.msg.trans p.inputs.message
  have dst := h.dst.trans p.inputs.domain
  have work := h.work.trans p.inputs.work
  have keep := (saved_frame p.inputs.room h).access
  change s.reg 19#5 = _ at work
  change s.reg 10#5 = _ at msg
  change s.reg 11#5 = _ at dst
  constructor
  · apply retained_access keep; rw [work]; exact p.lengthWrite
  · apply retained_access keep; rw [work]; exact p.outputWrite
  · apply retained_access keep; rw [msg]; exact p.msgRead
  · apply retained_access keep; rw [dst]; exact p.dstRead
  · apply retained_access keep; rw [work]; exact p.scratchWrite

#print axioms retained_write_all
#print axioms retained_access
#print axioms Initial.ready
#print axioms Initial.header

end Crypto.BlsHashToG2Point.RISCV64.Stages
