import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.Kzg.BatchImages.IndexCheck (Request data)
open Crypto.KzgCellIndices (indexAddress)

structure Frame (c : Context) (l : Layout) (v : Input) (u s : CPU) : Prop where
  ready : (Request.recover v).Continue
  kept : Retained l v u s
  saved : Preserved u s
  image : Installed c s

structure Cursor (c : Context) (l : Layout) (v : Input) (u : CPU) (i : Nat) (s : CPU) :
    Prop extends Frame c l v u s where
  index : (s.reg 5).toNat = i+1

variable {c : Context} {l : Layout} {v : Input} {u s t : CPU} {i : Nat}

theorem Frame.keep (h : Frame c l v u s) (eq : Keep s t) : Frame c l v u t := by
  obtain ⟨r,m,n⟩ := eq
  unfold bank at r
  rw [Registers.mk.injEq] at r
  obtain ⟨top,k,d,a,w,b,p⟩ := r
  have e := h.kept
  refine ⟨h.ready,⟨top.trans e.stack,?_,?_,
    k.trans e.settings,d.trans e.indices,a.trans e.cells,w.trans e.work,b.trans e.result,
    p.trans e.proofs,?_⟩,?_,Blocks.sameImage h.image m⟩
  · rw [m]; exact e.contents
  · rw [m]; exact e.outside
  · rw [n]; exact e.n
  · unfold Preserved; rw [m]; exact h.saved

theorem Frame.count (h : Frame c l v u s) : (s.reg 23).toNat = v.indices.length := by
  exact h.kept.n

theorem Cursor.position (h : Cursor c l v u i s) :
    slot s = indexAddress (data l.indices (.recover v)) (i+1) := by
  rw [slot,h.kept.indices,← h.index,indexAddress,BitVec.add_comm (_ <<< _)]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl

theorem Cursor.decision (h : Cursor c l v u i s) (more : i+1 < v.indices.length) :
    bad s ↔ descends v i := by
  rw [bad,h.position]
  exact readPair h.kept.contents more

#print axioms Frame.keep
#print axioms Frame.count
#print axioms Cursor.position
#print axioms Cursor.decision
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
