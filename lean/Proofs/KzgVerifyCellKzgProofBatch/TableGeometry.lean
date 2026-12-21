import Proofs.KzgVerifyCellKzgProofBatch.SearchRecord
import Proofs.KzgVerifyCellKzgProofBatch.Columns
import Proofs.KzgVerifyCellKzgProofBatch.Frame

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_valid)
open SearchSlots (Separate Encoded)
open EthLib.Cryptography.Kzg (KZGCommitment)

def cell (l : Layout) (v : Input) (col i : Nat) :=
  regionSlice (Columns.area l v col) (8 * i) 8

def source (l : Layout) (v : Input) (i : Nat) :=
  l.commitments.item 48 v.commitments.size i

structure Room (l : Layout) (v : Input) (k : Stack) : Prop where
  space : l.Space v k
  ready : Ready v
  frame : 120 ≤ k.own

variable {l : Layout} {v : Input} {k : Stack} {i col : Nat} {m : Arm64.Memory}

theorem Room.separate (h : Room l v k) (a : Address)
    (valid : (⟨a,8⟩ : Region).Valid) (away : k.full.Disjoint ⟨a,8⟩) :
    Separate k.body a := by
  have room := h.space.room
  have localValid : k.localFrame.Valid :=
    stackRegion_valid _ _ (by unfold Stack.fits Stack.size at room; omega)
  have fits : 0 + 120 ≤ k.localFrame.bytes := h.frame
  have small : regionSlice k.localFrame 0 120 = ⟨k.body,120⟩ := by
    simp [regionSlice,Stack.localFrame,Crypto.HMACSHA256.stackRegion,Stack.body]
  have inside := regionSlice_inside _ _ _ localValid fits
  have size := regionSlice_valid _ _ _ localValid fits
  rw [small] at size inside
  exact ⟨size,valid,fun p hit => away p ⟨Stack.local_in room p (inside p hit.1),hit.2⟩⟩

theorem Room.location (h : Room l v k) (column : col < 2) (lt : i < v.commitments.size) :
    (cell l v col i).Valid ∧ Within (cell l v col i) (l.scratch v) ∧
    Separate k.body (cell l v col i).base := by
  have u := Columns.usable h.space.valid h.ready col (by omega)
  have fits : 8 * i + 8 ≤ (Columns.area l v col).bytes := by
    change 8 * i + 8 ≤ Columns.bytes v.commitments.size col
    match col with
    | 0 | 1 => simp only [Columns.bytes]; omega
  have valid := regionSlice_valid _ _ _ u.valid fits
  have inside : Within (cell l v col i) (l.scratch v) :=
    fun p hit => u.inside p (regionSlice_inside _ _ _ u.valid fits p hit)
  exact ⟨valid,inside,h.separate _ valid (fun p hit => h.space.scratch p ⟨hit.1,inside p hit.2⟩)⟩

theorem Room.encoded (h : Room l v k) (data : l.Contents v m)
    (lt : i < v.commitments.size) {key : KZGCommitment} (b : v.commitments[i] = key.bytes) :
    Encoded k.body m (source l v i).base key := by
  refine ⟨?_,(data.key i lt).trans b⟩
  intro j hj
  obtain ⟨valid,inside⟩ := h.space.valid.commitments.item lt
  have fits : 8*j + 8 ≤ (source l v i).bytes := by change 8*j + 8 ≤ 48; omega
  refine h.separate _ (regionSlice_valid _ _ _ valid fits) ?_
  intro p hit
  exact h.space.inputs .commitments p ⟨hit.1,inside p (regionSlice_inside _ _ _ valid fits p hit.2)⟩

#print axioms Room.location
#print axioms Room.encoded
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
