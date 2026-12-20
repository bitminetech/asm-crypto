import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPadSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs Added NativePacket)
open Transport (origin destAddr)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.VerifyImpl (Twist install)
open Crypto.BlsFp12Conjugate (copyWords)

structure Setup (ctx : Context) (r : Region) (s : CPU) where
  xy : Transport.Site ctx .twist s
  before : s.reg 24 = pairs r
  middle : CPU
  moved : middle = xy.out
  one : Transport.Site ctx .real middle
  after : middle.reg 24 = pairs r
  fixed : Twist s.mem (origin ctx.base s .twist) (origin ctx.base middle .real)
  valid : (⟨origin ctx.base middle .real,48⟩ : Region).Valid
  apart : (slot r 525512 288).Disjoint ⟨origin ctx.base middle .real,48⟩
  last : CPU
  copied : last = one.out
  zero : PacketPad.Start ctx r last

variable {ctx : Context} {v : Input} {r : Region} {s t u : CPU} {a : Batch}

theorem Setup.dest (h : Setup ctx r s) :
    destAddr s .twist = pairs r + 584#64 ∧
    destAddr h.middle .real = pairs r + 584#64 + 192#64 := by
  simp only [destAddr,h.before,h.after,BitVec.add_assoc]
  exact ⟨trivial,rfl⟩

theorem Setup.first (h : Setup ctx r s) :
    h.middle.reg 2 = s.reg 2 ∧ h.middle.mem =
      copyWords s.mem (pairs r + 584#64) (origin ctx.base s .twist) 24 := by
  obtain ⟨_,sp,m,_⟩ := h.xy.result
  rw [h.dest.1] at m
  rw [h.moved]
  exact ⟨sp,m⟩

theorem Setup.second (h : Setup ctx r s) :
    h.last.reg 2 = s.reg 2 ∧ h.last.mem =
      copyWords h.middle.mem (pairs r + 584#64 + 192#64) (origin ctx.base h.middle .real) 6 := by
  obtain ⟨_,sp,m,_⟩ := h.one.result
  rw [h.dest.2] at m
  rw [h.copied]
  exact ⟨sp.trans h.first.1,m⟩

def Setup.trace (h : Setup ctx r s) : Events := h.xy.trace ++ h.one.trace ++ PacketPad.log h.last

def Setup.out (h : Setup ctx r s) := PacketPad.cpu h.last

theorem Setup.result (h : Setup ctx r s) (ready : Ready r v.capacity v.blobs.size)
    (before : Added v r s.mem a) :
    h.out.pc = ctx.base + 1220#64 ∧ h.out.reg 2 = s.reg 2 ∧
    NativePacket (pairs r) h.out.mem v.setup a ∧ h.trace.length ≤ 326 := by
  obtain ⟨pos,sp,ram⟩ := h.zero.state
  refine ⟨pos,sp.trans h.second.1,before.finish ready h.fixed h.valid h.apart ?_,?_⟩
  · unfold out
    rw [ram,h.second.2,h.first.2,install,BitVec.add_assoc (pairs r) 584#64 240#64]
    rfl
  · rw [trace,List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add h.xy.result.2.2.2 h.one.result.2.2.2) (PacketPad.length _)

theorem Setup.pair (h : Setup ctx r s) (g : Setup ctx r t)
    (stack : s.reg 2 = t.reg 2) : h.trace = g.trace := by
  have mid := h.first.1.trans (stack.trans g.first.1.symm)
  have last := h.second.1.trans (stack.trans g.second.1.symm)
  have xy := h.xy.same g.xy stack rfl (h.dest.1.trans g.dest.1.symm)
  have one := h.one.same g.one mid rfl (h.dest.2.trans g.dest.2.symm)
  rw [trace,trace,xy,one,h.zero.trace g.zero last]

#print axioms Setup.dest
#print axioms Setup.first
#print axioms Setup.second
#print axioms Setup.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist
