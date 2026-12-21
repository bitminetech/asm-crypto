import Proofs.KzgVerifyCellKzgProofBatch.PointRow
import Proofs.KzgVerifyCellKzgProofBatch.TableState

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

open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open PointRow (make)

structure Impact (k : Stack) (depth : Nat) (r : PointRow) (m n : Arm64.Memory) : Prop where
  small : depth ≤ k.depth
  writes : ∀ q, ¬(stackRegion k.child depth).Contains q → ¬k.returnSlot.Contains q →
    ¬r.output.Contains q → n.cells q = m.cells q

variable {n : Arm64.Memory} {d t : Nat} {proof : Bool} {r : PointRow}

theorem Impact.outside (h : Impact k d r m n) (fits : k.fits) (q : Address)
    (stack : ¬k.full.Contains q) (out : ¬r.output.Contains q) : n.cells q = m.cells q :=
  h.writes q (fun hit => stack (Stack.child_in fits h.small q hit))
    (fun hit => stack (Stack.link_in fits q hit)) out

theorem Impact.localFrame (h : Impact k d r m n) (space : l.Space v k)
    (dest : Within r.output (l.scratch v)) : Unchanged m n k.localFrame := by
  intro q hit
  exact h.writes q (fun z => Stack.child_local space.room h.small q ⟨z,hit⟩)
    (fun z => Stack.link_local space.room q ⟨z,hit⟩)
    (fun z => space.scratch q ⟨Stack.local_in space.room q hit,dest q z⟩)

theorem Room.localWord (h : Room l v k) (same : Unchanged m n k.localFrame) (off : Nat)
    (small : off ≤ 112) :
    n.read64 (k.body + BitVec.ofNat 64 off) = m.read64 (k.body + BitVec.ofNat 64 off) := by
  have room := h.space.room
  have valid : k.localFrame.Valid :=
    stackRegion_valid _ _ (by unfold Stack.fits Stack.size at room; omega)
  have fits : off + 8 ≤ k.localFrame.bytes :=
    Nat.le_trans (show off + 8 ≤ 120 by omega) h.frame
  exact keep_word (same.sub (regionSlice_inside _ _ _ valid fits))
    (regionSlice_valid _ _ _ valid fits)

theorem Slots.keep (h : Slots l v k p m) (room : Room l v k) (same : Unchanged m n k.localFrame) :
    Slots l v k p n :=
  ⟨fun i => (room.localWord same (8 * i.val) (by omega)).trans (h.pointers i),
   (room.localWord same 88 (by decide)).trans h.count⟩

theorem Impact.data (h : Impact k d (make l v proof i t) m n) (space : l.Space v k)
    (ok : (make l v proof i t).Valid) (data : l.Contents v m) : l.Contents v n := by
  apply data.keep space.valid
  · intro src q hit
    exact h.outside space.room q (fun z => space.inputs src q ⟨z,hit⟩)
      (fun z => (space.valid.stable src).1 q ⟨hit,ok.buffer.inside q z⟩)
  · intro q hit
    have eq : regionSlice (l.scratch v) 0 8 = l.header := by simp [Layout.header,Layout.scratch,regionSlice]
    have header := ok.buffer.header
    exact h.outside space.room q (fun z => space.scratch q ⟨z,space.valid.header_in q hit⟩)
      (fun z => header q ⟨eq.symm ▸ hit,z⟩)

theorem Impact.unchanged (h : Impact k d (make l v proof i t) m n) (room : Room l v k)
    (ok : (make l v proof i t).Valid) (c : col < 2) : Unchanged m n (Columns.area l v col) := by
  have u := Columns.usable room.space.valid room.ready col (by omega)
  have sep : (Columns.area l v col).Disjoint (make l v proof i t).output := by
    have fits := ok.ready.space
    have bound := ok.kept
    have lt := ok.range
    apply ok.ready.separate
    · change Columns.offset v.commitments.size col + Columns.bytes v.commitments.size col ≤
        (make l v proof i t).offset + 144*(make l v proof i t).destination
      match col with
      | 0 | 1 => simp only [Columns.offset,Columns.bytes,PointRow.offset,make]; omega
    · unfold PointRow.offset
      split <;> omega
  intro q hit
  exact h.outside room.space.room q (fun z => room.space.scratch q ⟨z,u.inside q hit⟩)
    (fun z => sep q ⟨hit,z⟩)

theorem State.point (h : State l v k p m) (change : Impact k d (make l v proof i t) m n)
    (ok : (make l v proof i t).Valid) : State l v k p n :=
  ⟨h.room,change.data h.room.space ok h.data,
    h.stored.keep h.room (change.unchanged h.room ok (by decide)) (change.unchanged h.room ok (by decide)),
    h.slots.keep h.room (change.localFrame h.room.space ok.buffer.inside)⟩

#print axioms Impact.data
#print axioms Impact.unchanged
#print axioms State.point
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
