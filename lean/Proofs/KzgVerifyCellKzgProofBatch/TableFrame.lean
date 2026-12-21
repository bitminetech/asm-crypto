import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate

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

theorem Room.localWrite (h : Room l v k) (m : Arm64.Memory) (a x : Address)
    (small : a.toNat ≤ 112) : Layout.StackOnly k m (m.write64 (k.body+a) x) := by
  have fits : a.toNat + 8 ≤ k.localFrame.bytes :=
    Nat.le_trans (show a.toNat + 8 ≤ 120 by omega) h.frame
  have room := h.space.room
  have localValid : k.localFrame.Valid :=
    Crypto.HMACSHA256.stackRegion_valid _ _ (by unfold Stack.fits Stack.size at room; omega)
  have e : regionSlice k.localFrame a.toNat 8 = ⟨k.body+a,8⟩ := by
    simp [regionSlice,Stack.localFrame,Crypto.HMACSHA256.stackRegion,Stack.body]
  have valid := regionSlice_valid _ _ _ localValid fits
  have inside := regionSlice_inside _ _ _ localValid fits
  rw [e] at valid inside
  exact fun q away => outside_store _ _ valid q (fun hit => away (Stack.local_in room q (inside q hit)))

theorem Room.cellWrite (r : Room l v k) (c : col < 2) (lt : i < v.commitments.size)
    (data : l.Contents v m) (x : Address) : l.Contents v (m.write64 (cell l v col i).base x) := by
  obtain ⟨valid,inside,_⟩ := r.location c lt
  apply data.keep r.space.valid
  · intro src q hit
    exact outside_store _ _ valid q (fun loc => (r.space.valid.stable src).1 q ⟨hit,inside q loc⟩)
  · intro q hit
    have u := Columns.usable r.space.valid r.ready col (by omega)
    have eq : regionSlice (l.scratch v) 0 8 = l.header := by simp [Layout.header,Layout.scratch,regionSlice]
    have dis := u.header
    rw [eq] at dis
    exact outside_store _ _ valid q (fun loc => dis q ⟨hit,r.inside c lt q loc⟩)

theorem Room.content (r : Room l v k) (data : l.Contents v m)
    (lt : p.size < v.commitments.size) (key : KZGCommitment) :
    l.Contents v (update l v k p key m) := by
  apply r.cellWrite (by decide) lt
  have step : l.Contents v (SearchSlots.step m k.body (p.index key)) :=
    r.space.transport data (r.localWrite _ 96#64 _ (by decide))
  simp only [retain]
  split
  · have inserted := r.cellWrite (show 0 < 2 by decide) (lt_of_le_of_lt p.sizes.1 lt) step
      (source l v p.size).base
    exact r.space.transport inserted (r.localWrite _ 88#64 _ (by decide))
  · exact step

structure Slots (l : Layout) (v : Input) (k : Stack) (p : Prefix) (m : Arm64.Memory) : Prop where
  pointers : ∀ i : Fin 11, m.read64 (k.body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  count : m.read64 (k.body + 88#64) = BitVec.ofNat 64 p.keys.size

theorem Slots.localWrite (h : Slots l v k p m) (a x : Address) (choice : a = 96#64 ∨ a = 104#64) :
    Slots l v k p (m.write64 (k.body+a) x) := by
  have small : ∀ i : Fin 11, ∀ j : Fin 8,
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - a).toNat := by
    rcases choice with rfl | rfl <;> decide +kernel
  constructor
  · intro i
    rw [VerifyBlobKzgProofBatch.StackSlots.other _ _ _ _ _ (small i)]
    exact h.pointers i
  · rcases choice with rfl | rfl <;>
      rw [VerifyBlobKzgProofBatch.StackSlots.other _ _ _ _ _ (by decide +kernel),h.count]

theorem Slots.cellWrite (h : Slots l v k p m) (r : Room l v k) (c : col < 2)
    (lt : i < v.commitments.size) (x : Address) :
    Slots l v k p (m.write64 (cell l v col i).base x) := by
  have sep := (r.location c lt).2.2
  have small : ∀ j : Fin 11, (BitVec.ofNat 64 (8 * j.val)).toNat ≤ 112 := by decide +kernel
  exact ⟨fun j => (sep.unchanged _ _ _ (small j)).trans (h.pointers j),
    (sep.unchanged _ _ 88#64 (by decide)).trans h.count⟩

#print axioms Room.localWrite
#print axioms Room.content
#print axioms Slots.localWrite
#print axioms Slots.cellWrite
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
