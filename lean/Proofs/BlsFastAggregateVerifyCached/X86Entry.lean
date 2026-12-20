import Proofs.BlsFastAggregateVerifyCached.Effect
import Proofs.BlsFastAggregateVerifyCached.X86Saved
import Proofs.BlsFastAggregateVerifyCached.X86HeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


def linkSlot (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure Link (l : Layout) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  work : l.scratch.Disjoint (linkSlot a)
  out : l.out.Disjoint (linkSlot a)
  cache : l.table.cache.Disjoint (linkSlot a)
  stackAway : (stack a).full.Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Space l (stack a) msg dst
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l msg dst (memory a)
  msgRead : ∀ p, DataByte (rd (msg.region.base+16#64)) p → canonical p = true ∧ auth.readable p
  sizeRead : ∀ p, DataByte (rd l.scratch.base) p → canonical p = true ∧ auth.readable p
  regs : EntryRegs l msg base a
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 328#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  failed : canonical (base+1029#64) = true
  argument : ∀ p, DataByte (rd (a.regs.get .rsp + 8#64)) p → canonical p = true ∧ auth.readable p
  argumentApart : (stack a).full.Disjoint ⟨a.regs.get .rsp+8#64,8⟩
  code : CodeAuthority (bytes fast) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes fast) base s

theorem Entry.capture (p : Entry l msg dst base fast auth a) : Captured a (start a) :=
  capture_effect a p.regs.live

theorem Entry.effect (p : Entry l msg dst base fast auth a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

def checked (a : Cpu) := afterGate (start a)

variable (p : Entry l msg dst base fast auth a)
include p

theorem Entry.at_gate : (start a).rip = base + 17#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.header : Wrapper.HeaderAccess auth (start a) := by
  intro access hit
  simp only [Wrapper.headerRows,p.capture.work,p.regs.work,p.capture.message,p.regs.message,List.flatten_cons,List.flatten_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact p.msgRead
  · exact p.sizeRead

theorem Entry.shorter_iff :
    (capacity (start a)).toNat < (needed (start a)).toNat ↔ ¬l.fits := by
  have d := p.effect.saved p.inputs p.data
  unfold capacity needed
  rw [p.capture.message,p.regs.message,p.capture.work,p.regs.work,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  exact shorter p.inputs.valid d.capacity d.needed

theorem Entry.small_pc (small : ¬l.fits) :
    (checked a).rip = base + BitVec.ofNat 64 1029 := by
  simp only [checked,afterGate,if_pos (p.shorter_iff.mpr small),p.at_gate,BitVec.add_assoc]
  rfl

theorem Entry.next_pc (fit : l.fits) :
    (checked a).rip = base + BitVec.ofNat 64 36 := by
  have enough := mt p.shorter_iff.mp (not_not.mpr fit)
  simp only [checked,afterGate,if_neg enough,p.at_gate,BitVec.add_assoc]
  rfl

theorem Entry.frame_checked : Frame (stack a) (memory a) (memory (checked a)) := p.effect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.at_gate
#print axioms Entry.header
#print axioms Entry.shorter_iff
#print axioms Entry.small_pc
#print axioms Entry.next_pc
#print axioms Entry.frame_checked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
