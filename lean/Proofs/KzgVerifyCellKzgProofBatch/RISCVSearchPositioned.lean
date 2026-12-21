import Proofs.KzgVerifyCellKzgProofBatch.TableState
import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchSnapshot

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : CPU}

structure Positioned (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (key : KZGCommitment) (s : CPU) : Prop where
  gate : Rows.Return c .commitments true s
  table : Table.State l v k p s.mem
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  stack : s.reg 2 = k.body
  idx : row s = BitVec.ofNat 64 p.size
  current : second s = (source l v p.size).base
  write : W s.mem (Block.addr s)

theorem Positioned.start (h : Positioned c l v k p key s) : Block.At c .reset (passed s) := by
  obtain ⟨keep,m,_⟩ := Rows.gate_frame .commitments s
  refine ⟨h.gate.position,Blocks.sameImage h.gate.image m,?_⟩
  rw [Block.rights]
  exact h.write

theorem Positioned.frame (h : Positioned c l v k p key s) :
    let u := passed s
    u.reg 2 = k.body ∧ u.mem = s.mem ∧ row u = BitVec.ofNat 64 p.size ∧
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
