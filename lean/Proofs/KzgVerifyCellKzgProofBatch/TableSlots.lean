import Proofs.KzgVerifyCellKzgProofBatch.TableFrame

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

theorem Slots.countWrite (h : Slots l v k p m) (p' : Prefix) :
    Slots l v k p' (m.write64 (k.body+88#64) (BitVec.ofNat 64 p'.keys.size)) := by
  have other : ∀ i : Fin 11, ∀ j : Fin 8,
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 88#64).toNat := by decide +kernel
  exact ⟨fun i => (VerifyBlobKzgProofBatch.StackSlots.other _ _ _ _ _ (other i)).trans (h.pointers i),
    same _ _ _⟩

theorem Slots.push (h : Slots l v k p m) (r : Room l v k) (lt : p.size < v.commitments.size)
    (key : KZGCommitment) : Slots l v k (p.push key) (update l v k p key m) := by
  apply Slots.cellWrite _ r (by decide) lt
  have init : Slots l v k p (SearchSlots.step m k.body (p.index key)) :=
    h.localWrite 96#64 _ (.inl rfl)
  have keys := (p.growth key).1
  simp only [retain]
  split
  · rename_i new
    rw [if_pos new] at keys
    have extra := init.cellWrite r (show 0 < 2 by decide) (lt_of_le_of_lt p.sizes.1 lt)
      (source l v p.size).base
    have count := extra.countWrite (p.push key)
    rw [keys,Array.size_push] at count
    rw [new]
    rw [new] at count
    exact count
  · rename_i old
    rw [if_neg old] at keys
    exact ⟨init.pointers,by rw [keys]; exact init.count⟩

theorem Room.stable (r : Room l v k) (lt : p.size < v.commitments.size)
    (key : KZGCommitment) (m : Arm64.Memory) (q : Address) (stack : ¬k.full.Contains q)
    (ptr : ¬(Columns.area l v 0).Contains q) (places : ¬(Columns.area l v 1).Contains q) :
    (update l v k p key m).cells q = m.cells q := by
  have pointer := lt_of_le_of_lt p.sizes.1 lt
  have outside (col i : Nat) (c : col < 2) (hi : i < v.commitments.size)
      (miss : ¬(Columns.area l v col).Contains q) (n : Arm64.Memory) (a : Address) :
      (n.write64 (cell l v col i).base a).cells q = n.cells q :=
    outside_store _ _ (r.location c hi).1 q (fun hit => miss (r.inside c hi q hit))
  rw [update,outside 1 _ (by decide) lt places]
  simp only [retain,SearchSlots.step]
  split
  · rw [r.localWrite _ 88#64 _ (by decide) q stack,addPointer,
      outside 0 _ (by decide) pointer ptr]
    exact r.localWrite _ 96#64 _ (by decide) q stack
  · exact r.localWrite _ 96#64 _ (by decide) q stack

#print axioms Slots.push
#print axioms Room.stable
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
