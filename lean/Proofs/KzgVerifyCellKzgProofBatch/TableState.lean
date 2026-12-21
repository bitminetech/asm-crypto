import Proofs.KzgVerifyCellKzgProofBatch.TableSlots

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word outside_store)
open EthLib.Cryptography.Kzg (KZGCommitment)
open VerifyBlobKzgProofBatch.StackSlots (same)

variable {l : Layout} {v : Input} {k : Stack} {m : Arm64.Memory} {p : Prefix}
  {i j col : Nat} {key : KZGCommitment}

structure State (l : Layout) (v : Input) (k : Stack) (p : Prefix) (m : Arm64.Memory) : Prop where
  room : Room l v k
  data : l.Contents v m
  stored : Stored l v p m
  slots : Slots l v k p m

namespace State

theorem initial (r : Room l v k) (data : l.Contents v m) (slots : Slots l v k .empty m) :
    State l v k .empty m := ⟨r,data,Stored.empty _ _ _,slots⟩

theorem stack (h : State l v k p m) (a x : Address) (choice : a = 96#64 ∨ a = 104#64) :
    State l v k p (m.write64 (k.body+a) x) := by
  have small : a.toNat ≤ 112 := by rcases choice with rfl | rfl <;> decide
  exact ⟨h.room,h.room.space.transport h.data (h.room.localWrite _ _ _ small),
    h.stored.stack h.room _ _ small,h.slots.localWrite _ _ choice⟩

theorem push (h : State l v k p m) (lt : p.size < v.commitments.size)
    (b : v.commitments[p.size] = key.bytes) :
    State l v k (p.push key) (update l v k p key m) :=
  ⟨h.room,h.room.content h.data lt key,h.stored.push h.room lt b,h.slots.push h.room lt key⟩

theorem bounded (h : State l v k p m) : p.keys.size < 2^64 := by
  have space := h.room.ready.space
  have cap := h.room.space.valid.capacity
  have small := p.sizes.1.trans h.stored.valid.count
  change 2097152 + 8192 * v.commitments.size ≤ v.capacity at space
  omega

theorem count (h : State l v k p m) : (m.read64 (k.body+88#64)).toNat = p.keys.size := by
  rw [h.slots.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.bounded]

theorem pointers (h : State l v k p m) : m.read64 k.body = (Columns.area l v 0).base := by
  simpa using h.slots.pointers 0

theorem places (h : State l v k p m) : m.read64 (k.body+8#64) = (Columns.area l v 1).base :=
  h.slots.pointers 1

#print axioms stack
#print axioms push
#print axioms count
end State
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
