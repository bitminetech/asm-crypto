import Proofs.KzgVerifyCellKzgProofBatch.TableState
import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchSnapshot

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : State}

structure Positioned (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (key : KZGCommitment) (s : State) : Prop where
  gate : Rows.Return c .commitments true s
  table : Table.State l v k p s.mem
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  stack : s.sp = k.body
  idx : row s = BitVec.ofNat 64 p.size
  current : second s = (source l v p.size).base
  aligned : s.spAligned = true
  write : s.mem.canWrite (Block.addr s) 8 = true

theorem Positioned.start (h : Positioned c l v k p key s) : Block.At c .reset (passed s) := by
  obtain ⟨keep,m,_⟩ := Rows.gate_frame .commitments s
  refine ⟨h.gate.position,Blocks.sameImage h.gate.image m,keep.2.2.2.2.2.2.2.2.2.trans h.gate.live,?_,?_⟩
  · exact h.aligned
  · exact h.write

theorem Positioned.frame (h : Positioned c l v k p key s) :
    let u := passed s
    u.sp = k.body ∧ u.mem = s.mem ∧ row u = BitVec.ofNat 64 p.size ∧
    second u = (source l v p.size).base := by
  obtain ⟨keep,m,r⟩ := Rows.gate_frame .commitments s
  exact ⟨keep.1.trans h.stack,m,r.2.1.trans h.idx,r.2.2.trans h.current⟩

theorem Positioned.snapshot (h : Positioned c l v k p key s) :
    Snapshot l v k p key (reset (passed s)) := by
  obtain ⟨sp,mem,i,q⟩ := h.frame
  obtain ⟨_,keep,m,r,j⟩ := h.start.reset_effect
  rw [sp,mem] at m
  have t : Table.State l v k p (reset (passed s)).mem := by
    rw [m]
    exact h.table.stack 96#64 0 (.inl rfl)
  exact ⟨t.room,t.stored,t.data,h.lt,h.bytes,keep.1.trans sp,t.pointers,t.places,j.trans i,r.trans q⟩

#print axioms Positioned.start
#print axioms Positioned.frame
#print axioms Positioned.snapshot
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
