import Proofs.KzgVerifyCellKzgProofBatch.TableWrites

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

structure Stored (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) : Prop where
  valid : p.Valid v
  pointers : ∀ i < p.keys.size, value l v m 0 i = (source l v (p.origin i)).base
  places : ∀ (i : Nat) (hi : i < p.places.size), value l v m 1 i = BitVec.ofNat 64 p.places[i]

theorem Stored.empty (l : Layout) (v : Input) (m : Arm64.Memory) : Stored l v .empty m :=
  ⟨Prefix.empty_valid _,fun i hi => (Nat.not_lt_zero i hi).elim,fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Stored.keep {n : Arm64.Memory} (h : Stored l v p m) (r : Room l v k)
    (ptr : Unchanged m n (Columns.area l v 0)) (idx : Unchanged m n (Columns.area l v 1)) :
    Stored l v p n := by
  constructor
  · exact h.valid
  · intro i lt
    have small := lt_of_lt_of_le lt (p.sizes.1.trans h.valid.count)
    exact (keep_word (ptr.sub (r.inside (by decide) small)) (r.location (by decide) small).1).trans
      (h.pointers i lt)
  · intro i lt
    have small := lt_of_lt_of_le lt (p.sizes.2.le.trans h.valid.count)
    exact (keep_word (idx.sub (r.inside (by decide) small)) (r.location (by decide) small).1).trans
      (h.places i lt)

theorem Stored.stack (h : Stored l v p m) (r : Room l v k) (a x : Address) (small : a.toNat ≤ 112) :
    Stored l v p (m.write64 (k.body+a) x) := by
  constructor
  · exact h.valid
  · intro i lt
    have bound := lt_of_lt_of_le lt (p.sizes.1.trans h.valid.count)
    exact (r.stack_write (show 0 < 2 by decide) bound m a x small).trans (h.pointers i lt)
  · intro i lt
    have bound := lt_of_lt_of_le lt (p.sizes.2.le.trans h.valid.count)
    exact (r.stack_write (show 1 < 2 by decide) bound m a x small).trans (h.places i lt)

theorem Stored.encoded (h : Stored l v p m) (r : Room l v k) (data : l.Contents v m)
    (lt : i < p.keys.size) :
    SearchSlots.Encoded k.body m (value l v m 0 i) p.keys[i] := by
  obtain ⟨_,bound,eq⟩ := h.valid.source i lt
  rw [h.pointers i lt]
  exact r.encoded data bound eq

def addPointer (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) :=
  m.write64 (cell l v 0 p.keys.size).base (source l v p.size).base

theorem Stored.append (h : Stored l v p m) (r : Room l v k) (lt : p.size < v.commitments.size) :
    Stored l v p (addPointer l v p m) := by
  have last := lt_of_le_of_lt p.sizes.1 lt
  have valid := (r.location (show 0 < 2 by decide) last).1
  constructor
  · exact h.valid
  · intro i hi
    have prev := (r.location (show 0 < 2 by decide) (lt_trans hi last)).1
    exact (read_other prev valid rfl rfl (r.earlier (by decide) hi last) _ _).trans (h.pointers i hi)
  · intro i hi
    have bound := lt_trans hi (lt_of_eq_of_lt p.sizes.2 lt)
    have prev := (r.location (show 1 < 2 by decide) bound).1
    exact (read_other prev valid rfl rfl
      (fun q z => r.columns last bound q z.symm) _ _).trans (h.places i hi)

#print axioms Stored.empty
#print axioms Stored.keep
#print axioms Stored.stack
#print axioms Stored.encoded
#print axioms Stored.append
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
