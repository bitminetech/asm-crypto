import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentRoute

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3900000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
open Blocks (Context)
open Arm64 (State)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Table (Prefix cell source)
open Crypto.ARM64.Imported (canWrite_write64 canRead_write64)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix}
  {key : KZGCommitment} {s : State}

def R (m : Arm64.Memory) (p : BitVec 64) := m.canRead p 8 = true
def W (m : Arm64.Memory) (p : BitVec 64) := m.canWrite p 8 = true

theorem R.after {m : Arm64.Memory} {p : BitVec 64} (h : R m p) (a v : BitVec 64) :
    R (m.write64 a v) p := canRead_write64 _ _ _ _ _ h

structure Permissions (l : Layout) (v : Input) (k : Stack) (m : Arm64.Memory) : Prop where
  table : R m k.body
  places : R m (k.body+8)
  count : W m (k.body+88)
  index : W m (k.body+96)
  readIndex : R m (k.body+96)
  readCount : R m (k.body+88)
  publish : ∀ i < v.commitments.size, W m (cell l v 1 i).base
  key : ∀ i < v.commitments.size, ∀ j : Nat, j < 6 →
    R m ((source l v i).base + BitVec.ofNat 64 (8*j))
  fetch : ∀ i < v.commitments.size, R m (cell l v 0 i).base
  insert : ∀ i < v.commitments.size, W m (cell l v 0 i).base

theorem Permissions.write {m : Arm64.Memory} (a : Permissions l v k m) (q z : BitVec 64) :
    Permissions l v k (m.write64 q z) := by
  have keep {w} (h : W m w) : W (m.write64 q z) w := by
    simpa only [W,canWrite_write64] using h
  exact ⟨a.table.after q z,a.places.after q z,keep a.count,keep a.index,
    a.readIndex.after q z,a.readCount.after q z,fun i hi => keep (a.publish i hi),
    fun i hi j hj => (a.key i hi j hj).after q z,fun i hi => (a.fetch i hi).after q z,
    fun i hi => keep (a.insert i hi)⟩

theorem Snapshot.permissions (h : Snapshot l v k p key s) (a : Permissions l v k s.mem) :
    Access p.keys s := by
  have lt := lt_of_le_of_lt p.sizes.1 h.lt
  constructor
  · rw [h.stack]; exact a.table
  · rw [h.stack]; exact a.places
  · rw [h.stack]; exact a.count
  · rw [Block.addr,h.stack]; exact a.index
  · rw [h.destination_eq]; exact a.publish _ h.lt
  · rw [h.current]; exact a.key _ h.lt
  · intro i hi
    rw [h.entry_eq]
    exact a.fetch _ (hi.trans lt)
  · intro i hi
    rw [h.pointer_eq i hi]
    exact a.key _ ((h.stored.valid.source i hi).1.trans h.lt)
  · rw [h.entry_eq]; exact a.insert _ lt

theorem Positioned.granted (h : Positioned c l v k p key s) (a : Permissions l v k s.mem) :
    Continue c l v k p key s := by
  refine ⟨h,h.snapshot.permissions ?_,?_,?_⟩
  · obtain ⟨sp,mem,_⟩ := h.frame
    rw [h.start.reset_effect.2.2.1,sp,mem]
    exact a.write _ _
  · rw [Block.addr,h.stack]; exact a.readIndex
  · rw [h.stack]; exact a.readCount

#print axioms Permissions.write
#print axioms Positioned.granted
#print axioms Snapshot.permissions
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
