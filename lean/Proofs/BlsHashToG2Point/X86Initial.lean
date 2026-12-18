import Proofs.BlsHashToG2Point.X86Saved

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)


variable {l : Layout} {top : BitVec 64} {c : Context}

structure Initial (base : BitVec 64) (auth : Authority) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a : Cpu) : Prop where
  inputs : Inputs l msg dst a
  topEq : top = savedAt (a.regs.get .rsp) 56
  pc : a.rip = base
  hashBase : c.base = CallSite.xmd.target hasADX base
  msgGrant : msg.Grant c.sc top 592
  dstGrant : dst.Grant c.sc top 592
  hashFrame : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2752).Contains p

  live : a.ms = none
  dir : a.flags.df = false
  save : ∀ i < 6, ∀ p, DataByte ⟨true,a.regs.get .rsp - BitVec.ofNat 64 (8*(i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false,top + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  lengthWrite : ∀ p, DataByte (wr l.work.base) p → canonical p = true ∧ auth.writable p
  outputWrite : ∀ p, DataByte (wr (l.work.base+8)) p → canonical p = true ∧ auth.writable p
  msgRead : ∀ p, DataByte (rd (msg.region.base+16)) p → canonical p = true ∧ auth.readable p
  dstRead : ∀ p, DataByte (rd (dst.region.base+16)) p → canonical p = true ∧ auth.readable p
  scratchWrite : ∀ p, DataByte (wr (l.work.base+1704)) p → canonical p = true ∧ auth.writable p
  supply : ∀ s, Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0 → Supply l base top auth s
  hash : ∀ s, Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0 → s.rip = c.base → s.regs.get .rsp = (top - 8#64) →
    s.mem.readSize .q (s.regs.get .rsp) = base + 68#64 → HashImage g s

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

theorem Initial.ready (p : Initial base auth g msg dst a) (f : Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0) (live : s.ms = none) :
    ReadyToBranch hasADX base auth s := (p.supply s f).ready (i := .field0) (Footprint.start _) live

theorem Initial.header (p : Initial base auth g msg dst a) (h : Captured a s) : Wrapper.HeaderAccess auth s := by
  have msg := h.msg.trans p.inputs.message
  have dst := h.dst.trans p.inputs.domain
  have work := h.work.trans p.inputs.work

  intro access hit
  simp only [headerRows,work,msg,dst,List.flatten_cons,List.flatten_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · exact p.lengthWrite
  · exact p.outputWrite
  · exact p.msgRead
  · exact p.dstRead
  · exact p.scratchWrite

#print axioms Initial.ready
#print axioms Initial.header

end Crypto.BlsHashToG2Point.X86_64.Stages
