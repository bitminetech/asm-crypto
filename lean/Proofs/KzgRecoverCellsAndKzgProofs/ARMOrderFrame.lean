import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.Kzg.BatchImages.IndexCheck (Request data)
open Crypto.KzgCellIndices (indexAddress allowed_index_read)

structure Frame (c : Context) (l : Layout) (v : Input) (u s : State) : Prop where
  ready : (Request.recover v).Continue
  kept : Retained l v u s
  saved : Preserved u s
  image : Installed c s

structure Cursor (c : Context) (l : Layout) (v : Input) (u : State) (i : Nat) (s : State) :
    Prop extends Frame c l v u s where
  index : (s.readReg64 .x26).toNat = i+1

variable {c : Context} {l : Layout} {v : Input} {u s t : State} {i : Nat}

theorem Frame.keep (h : Frame c l v u s) (eq : Keep s t) : Frame c l v u t := by
  obtain ⟨r,m,n,live⟩ := eq
  unfold bank at r
  rw [Registers.mk.injEq] at r
  obtain ⟨top,k,d,a,w,b,p⟩ := r
  have e := h.kept
  refine ⟨h.ready,⟨top.trans e.stack,?_,?_,live.trans e.live,
    k.trans e.settings,d.trans e.indices,a.trans e.cells,w.trans e.work,b.trans e.result,
    p.trans e.proofs,?_⟩,?_,Blocks.sameImage h.image m⟩
  · rw [m]; exact e.contents
  · rw [m]; exact e.outside
  · rw [n]; exact e.n
  · unfold Preserved; rw [m]; exact h.saved

theorem Frame.count (h : Frame c l v u s) : (s.readReg64 .x25).toNat = v.indices.length := by
  exact h.kept.n

theorem Cursor.position (h : Cursor c l v u i s) :
    slot s = indexAddress (data l.indices (.recover v)) (i+1) := by
  rw [slot,h.kept.indices,← h.index,indexAddress]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl

theorem Cursor.decision (h : Cursor c l v u i s) (more : i+1 < v.indices.length) :
    bad s ↔ descends v i := by
  rw [bad,h.position]
  exact readPair h.kept.contents more

theorem Cursor.reads (h : Cursor c l v u i s) (e : Entry l v u) (more : i+1 < v.indices.length) :
    s.mem.canRead (slot s - 8#64) 8 = true ∧ s.mem.canRead (slot s) 8 = true := by
  have ext := h.kept.contents.data.indicesStored.extent
  have read (j : Nat) (hj : j < v.indices.length) :=
    allowed_index_read s.mem (data l.indices (.recover v)) v.indices.length j ext.1 hj
      (fun p hit => by rw [show s.mem = _ from h.saved]; exact e.read .indices p (ext.2 p hit))
  have prev (x : Address) : indexAddress x (i+1) - 8#64 = indexAddress x i := by
    rw [indexAddress,indexAddress,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  rw [h.position,prev]
  exact ⟨read i (by omega),read _ more⟩

#print axioms Frame.keep
#print axioms Frame.count
#print axioms Cursor.position
#print axioms Cursor.decision
#print axioms Cursor.reads
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
