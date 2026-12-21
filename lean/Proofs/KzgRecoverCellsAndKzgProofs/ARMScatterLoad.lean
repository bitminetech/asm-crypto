import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

attribute [local irreducible] found args

def start (l : Layout) (v : Input) (i : Nat) := (CellRow.make l v i).poly.base
def stop (l : Layout) (v : Input) (j : Nat) := (target l v j).base

theorem Cursor.load (h : Cursor c l v u ys i s) (pos : At c .lookup s)
    (lt : i < v.indices.length) (read : s.mem.canRead (slot s) 8 = true) :
    Cursor c l v u ys i (found s) ∧ At c .args (found s) ∧
    (found s).readReg64 .x9 = BitVec.ofNat 64 (indexValue v.indices[i]) := by
  change s.pc = c.base + 276#64 at pos
  obtain ⟨pc,k,d,m,eq,val⟩ := lookup_effect s read
  refine ⟨h.same (stable k d m) eq,?_,val.trans (h.word lt)⟩
  rw [At,pc,pos,BitVec.add_assoc]
  rfl

theorem Cursor.src (h : Cursor c l v u ys i s) : source s = start l v i := by
  have e : s.readReg64 .x26 = BitVec.ofNat 64 i := by rw [← h.index,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [source,e,h.toHeld.bindings.work]
  have base : (CellRow.make l v i).array.base = l.work + 8 := by
    change (area l v .evaluations).base = _
    rw [Arena.base]
    simp [Arena.offset]
  rw [← base]
  exact CellRow.output_base _

theorem Cursor.dst (h : Cursor c l v u ys i s) (vld : s.readReg64 .x9 = BitVec.ofNat 64 j) :
    dest s = stop l v j := by
  rw [dest,h.base,vld]
  exact targetBase l v j

theorem Cursor.setup (h : Cursor c l v u ys i s) (pos : At c .args s)
    (lt : i < v.indices.length) (vld : s.readReg64 .x9 = BitVec.ofNat 64 (indexValue v.indices[i])) :
    Cursor c l v u ys i (args s) ∧ Move.Cursor .cell c (start l v i)
      (stop l v (indexValue v.indices[i])) 128 (args s) := by
  change s.pc = c.base + 280#64 at pos
  obtain ⟨k,d,m,pc,eq,ds,ss,cnt⟩ := args_effect s
  have cur := h.same (stable k d m) eq
  refine ⟨cur,?_,cur.image,cur.live,ss.trans h.src,ds.trans (h.dst vld),?_,fits h.table.room lt (Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter.index h.table.room.ready lt)⟩
  · rw [pc,pos,BitVec.add_assoc]
    rfl
  · change ((args s).readReg64 .x12).toNat = 128
    rw [cnt]
    rfl

#print axioms Cursor.load
#print axioms Cursor.src
#print axioms Cursor.dst
#print axioms Cursor.setup
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
