import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

attribute [local irreducible] found args

def start (l : Layout) (v : Input) (i : Nat) := (CellRow.make l v i).poly.base
def stop (l : Layout) (v : Input) (j : Nat) := (target l v j).base

theorem Cursor.load (h : Cursor c l v u ys i s) (pos : At c .lookup s)
    (lt : i < v.indices.length) :
    Cursor c l v u ys i (found s) ∧ At c .args (found s) ∧
    (found s).regs.get .rdi = BitVec.ofNat 64 (indexValue v.indices[i]) := by
  change s.rip = c.base + 280#64 at pos
  obtain ⟨pc,k,d,m,eq,val⟩ := lookup_effect s h.live
  refine ⟨h.same (stable k d m) eq,?_,val.trans (h.word lt)⟩
  rw [At,pc,pos,BitVec.add_assoc]
  rfl

theorem Cursor.src (h : Cursor c l v u ys i s) : source s = start l v i := by
  have e : s.regs.get .rdx = BitVec.ofNat 64 i := by rw [← h.index,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [source,e,h.toHeld.bindings.work]
  have base : (CellRow.make l v i).array.base = l.work + 8 := by
    change (area l v .evaluations).base = _
    rw [Arena.base]
    simp [Arena.offset]
  rw [← base]
  exact CellRow.output_base _

theorem Cursor.dst (h : Cursor c l v u ys i s) (vld : s.regs.get .rdi = BitVec.ofNat 64 j) :
    dest s = stop l v j := by
  have b : s.regs.get .r13 + 262144#64 = (area l v .extended).base := by
    rw [h.toHeld.bindings.work,Arena.base]
    rfl
  rw [dest,b,vld]
  exact targetBase l v j

theorem Cursor.setup (h : Cursor c l v u ys i s) (pos : At c .args s)
    (lt : i < v.indices.length) (vld : s.regs.get .rdi = BitVec.ofNat 64 (indexValue v.indices[i])) :
    Cursor c l v u ys i (args s) ∧ Move.Cursor .cell c (start l v i)
      (stop l v (indexValue v.indices[i])) 2048 (args s) := by
  change s.rip = c.base + 285#64 at pos
  obtain ⟨k,d,m,pc,eq,ds,ss,cnt⟩ := args_effect s h.live
  have cur := h.same (stable k d m) eq
  refine ⟨cur,?_,cur.image,cur.live,cur.base,cnt,ss.trans h.src,ds.trans (h.dst vld)⟩
  · rw [pc,pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.load
#print axioms Cursor.src
#print axioms Cursor.dst
#print axioms Cursor.setup
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
