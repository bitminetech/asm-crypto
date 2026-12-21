import Proofs.KzgVerifyCellKzgProofBatch.TableState
import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.X86RowBindings
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchSnapshot

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (byteView_read64 byteView_write64)
open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : Cpu}

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure Positioned (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (key : KZGCommitment) (s : Cpu) : Prop where
  gate : Rows.Return c .commitments true s
  table : Table.State l v k p (byteView s.mem)
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  stack : s.regs.get .rsp = k.body
  idx : row s = BitVec.ofNat 64 p.size
  keys : s.regs.get .rbp = (l.commitments.payload 48 v.commitments.size).base
  multiply : PermittedAccesses c.auth (Rows.gated .commitments s) Spill.multiply
    (Spill.operand (Rows.gated .commitments s))
  clear : Block.Allowed c .reset (passed s)

theorem Positioned.scale (h : Positioned c l v k p key s) :
    Spill.At c (Rows.gated .commitments s) := by
  obtain ⟨keep,m,_⟩ := Rows.gate_frame .commitments s
  exact ⟨h.gate.position,Blocks.sameImage h.gate.image m,keep.2.2.2.2.2.2.2.trans h.gate.live,h.multiply⟩

theorem Positioned.start (h : Positioned c l v k p key s) : Block.At c .reset (passed s) := by
  exact h.scale.reset h.clear

theorem Positioned.frame (h : Positioned c l v k p key s) :
    let u := passed s
    u.regs.get .rsp = k.body ∧ u.mem = s.mem ∧ row u = BitVec.ofNat 64 p.size ∧
    second u + u.regs.get .rbp = (source l v p.size).base := by
  obtain ⟨keep,m,r⟩ := Rows.gate_frame .commitments s
  obtain ⟨_,_,mem,stack,bp,cur⟩ := Spill.effect h.scale.live
  have sp := stack.trans keep.1
  refine ⟨sp.trans h.stack,mem.trans m,?_,?_⟩
  · rw [passed,row,Spill.scaled,sp,mem,m]
    exact h.idx
  · rw [passed,second,Spill.scaled,cur,bp,Spill.slot,keep.1,keep.2.2.1,m,h.keys]
    change row s * 48#64 + _ = _
    rw [h.idx,BitVec.add_comm,BitVec.mul_comm]
    unfold source VerifyBlobKzgProofBatch.ListBuffer.item Crypto.HMACSHA256.regionSlice
    simp only [BitVec.ofNat_mul]

theorem Positioned.snapshot (h : Positioned c l v k p key s) :
    Snapshot l v k p key (reset (passed s)) := by
  obtain ⟨sp,mem,i,q⟩ := h.frame
  obtain ⟨_,keep,m,r,j⟩ := h.start.reset_effect
  rw [sp,mem] at m
  have t : Table.State l v k p (byteView (reset (passed s)).mem) := by
    rw [m]
    exact h.table.stack 96#64 0 (.inl rfl)
  exact ⟨t.room,t.stored,t.data,h.lt,h.bytes,keep.1.trans sp,t.pointers,t.places,j.trans i,r.trans q⟩

#print axioms Positioned.start
#print axioms Positioned.frame
#print axioms Positioned.snapshot
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
