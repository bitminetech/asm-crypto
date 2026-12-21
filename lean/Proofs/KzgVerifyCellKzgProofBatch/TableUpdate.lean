import Proofs.KzgVerifyCellKzgProofBatch.TableStored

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

def retain (l : Layout) (v : Input) (k : Stack) (p : Prefix) (key : KZGCommitment)
    (m : Arm64.Memory) :=
  let j := p.index key
  let n := SearchSlots.step m k.body j
  if j = p.keys.size then
    (addPointer l v p n).write64 (k.body + 88#64) (BitVec.ofNat 64 (j+1))
  else n

def update (l : Layout) (v : Input) (k : Stack) (p : Prefix) (key : KZGCommitment)
    (m : Arm64.Memory) :=
  (retain l v k p key m).write64 (cell l v 1 p.size).base (BitVec.ofNat 64 (p.index key))

theorem Stored.retain (h : Stored l v p m) (r : Room l v k)
    (lt : p.size < v.commitments.size) (key : KZGCommitment) :
    Stored l v p (Table.retain l v k p key m) := by
  have n := h.stack r 96#64 (BitVec.ofNat 64 (p.index key)) (by decide)
  simp only [Table.retain]
  split
  · exact (n.append r lt).stack r _ _ (by decide)
  · exact n

theorem Room.added (r : Room l v k) (lt : p.size < v.commitments.size)
    (eq : p.index key = p.keys.size) :
    value l v (retain l v k p key m) 0 p.keys.size = (source l v p.size).base := by
  have bound := lt_of_le_of_lt p.sizes.1 lt
  simp only [retain,if_pos eq]
  rw [r.stack_write (by decide) bound _ _ _ (by decide),value,addPointer,same]

theorem Stored.push (h : Stored l v p m) (r : Room l v k)
    (lt : p.size < v.commitments.size) (b : v.commitments[p.size] = key.bytes) :
    Stored l v (p.push key) (update l v k p key m) := by
  have old := h.retain r lt key
  obtain ⟨keys,places,_⟩ := p.growth key
  have valid := (r.location (show 1 < 2 by decide) lt).1
  constructor
  · exact h.valid.push lt b
  · intro i hi
    have le : i ≤ p.keys.size := by
      rw [keys] at hi
      split at hi
      · rw [Array.size_push] at hi
        omega
      · exact hi.le
    have inside := lt_of_le_of_lt (le.trans p.sizes.1) lt
    refine (read_other (r.location (show 0 < 2 by decide) inside).1 valid rfl rfl
      (r.columns inside lt) _ _).trans ?_
    rcases Nat.eq_or_lt_of_le le with eq | prev
    · subst i
      have eq : p.index key = p.keys.size := by
        by_contra miss
        rw [keys,if_neg miss] at hi
        omega
      simpa only [Prefix.push,if_true] using r.added (m := m) lt eq
    · simpa only [Prefix.push,if_neg prev.ne] using old.pointers i prev
  · intro i hi
    have bound : i < p.places.size + 1 := by rw [places,Array.size_push] at hi; exact hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with eq | prev
    · subst i
      have new : (p.push key).places[p.places.size] = p.index key := by simp [places]
      rw [new,p.sizes.2,value,update,same]
    · have samePlace : (p.push key).places[i] = p.places[i] := by
        simp only [places]
        exact Array.getElem_push_lt prev
      have earlier := lt_of_lt_of_eq prev p.sizes.2
      have inside := lt_trans earlier lt
      rw [samePlace]
      exact (read_other (r.location (show 1 < 2 by decide) inside).1 valid rfl rfl
        (r.earlier (by decide) earlier lt) _ _).trans (old.places i prev)

#print axioms Stored.retain
#print axioms Room.added
#print axioms Stored.push
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
