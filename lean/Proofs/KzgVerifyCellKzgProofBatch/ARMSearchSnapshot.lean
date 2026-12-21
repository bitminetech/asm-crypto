import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchResume

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : State}

structure Snapshot (l : Layout) (v : Input) (k : Stack) (p : Prefix) (key : KZGCommitment)
    (s : State) : Prop where
  room : Room l v k
  stored : Stored l v p s.mem
  inputs : l.Contents v s.mem
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  stack : s.sp = k.body
  pointers : s.mem.read64 k.body = (Columns.area l v 0).base
  places : s.mem.read64 (k.body + 8#64) = (Columns.area l v 1).base
  idx : row s = BitVec.ofNat 64 p.size
  current : second s = (source l v p.size).base

theorem Snapshot.entry_eq (h : Snapshot l v k p key s) (i : Nat) :
    entry s i = (cell l v 0 i).base := by
  rw [entry,h.stack,h.pointers]
  rfl

theorem Snapshot.pointer_eq (h : Snapshot l v k p key s) (i : Nat) (lt : i < p.keys.size) :
    pointer s i = (source l v (p.origin i)).base := by
  rw [pointer,h.entry_eq,← h.stored.pointers i lt]
  rfl

theorem Snapshot.destination_eq (h : Snapshot l v k p key s) :
    destination s = (cell l v 1 p.size).base := by
  rw [destination,h.idx,h.stack,h.places]
  change _ = (Columns.area l v 1).base + BitVec.ofNat 64 (8*p.size)
  rw [BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 8)]
  exact congrArg _ (BitVec.shiftLeft_eq_mul_twoPow _ _)

theorem Snapshot.contents (h : Snapshot l v k p key s) : Contents p.keys key s := by
  constructor
  · rw [h.stack,h.current]
    exact h.room.encoded h.inputs h.lt h.bytes
  · intro i le
    rw [h.stack,h.entry_eq]
    exact (h.room.location (by decide) (lt_of_le_of_lt (le.trans p.sizes.1) h.lt)).2.2
  · intro i lt
    rw [h.stack,pointer,h.entry_eq]
    exact h.stored.encoded h.room h.inputs lt

theorem Snapshot.public (h : Snapshot l v k p key s) (g : Snapshot l v k p key t) :
    Public p.keys s t :=
  ⟨h.stack.trans g.stack.symm,fun i => (h.entry_eq i).trans (g.entry_eq i).symm,
    fun i lt => (h.pointer_eq i lt).trans (g.pointer_eq i lt).symm,
    fun i lt => h.contents.outside i lt.le,h.current.trans g.current.symm,
    h.destination_eq.trans g.destination_eq.symm⟩

theorem Snapshot.changes_eq (h : Snapshot l v k p key s) (m : Arm64.Memory) :
    changes m s p.keys key = Table.update l v k p key m := by
  simp only [changes,h.destination_eq,h.entry_eq,h.current,h.stack,Table.update,Table.retain,
    Table.addPointer,Prefix.index]
  split
  · rename_i eq
    rw [eq]
  · rfl

#print axioms Snapshot.contents
#print axioms Snapshot.public
#print axioms Snapshot.changes_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
