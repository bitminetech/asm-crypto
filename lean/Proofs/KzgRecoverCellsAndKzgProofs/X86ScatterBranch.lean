import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 850000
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

def move (b : Block) (s : Cpu) := execute (code b) s
def blockLog (b : Block) (s : Cpu) := rangeEvents (code b) s

def At (c : Context) (b : Block) (s : Cpu) :=
  s.rip = c.base + BitVec.ofNat 64 (offset b)

theorem Cursor.limit (h : Cursor c l v u ys i s) :
    (Control.count s).toNat = v.indices.length := by
  have e : Rows.count s = Control.count s := by simp [Rows.count,Control.count]
  rw [← e,h.size,h.table.room.ready.lengths]

theorem Cursor.branch (h : Cursor c l v u ys i s) (pos : At c .test s)
    (done : canonical (c.base + 322#64) = true) :
    Cursor c l v u ys i (move .test s) ∧
    (move .test s).rip = c.base + if i < v.indices.length then 280#64 else 322#64 := by
  change s.rip = c.base + 274#64 at pos
  have b := Control.branch s h.live (by rw [pos,BitVec.add_assoc]; exact done)
  rw [move,b]
  refine ⟨h.same ?_ rfl,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · change s.rip + (if (s.regs.get .rdx).toNat < (Control.count s).toNat then 6#64 else 48#64) = _
    rw [h.index,h.limit,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Stage.next (h : Stage c l v u ys (i+1) s)
    (eq : (s.regs.get .rdx).toNat = i) (pos : At c .back s) (lt : i < v.indices.length)
    (loop : canonical (c.base + 274#64) = true) :
    Cursor c l v u ys (i+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.rip = c.base + 316#64 at pos
  have n : (s.regs.get .rdx + 1#64).toNat = i+1 := by
    have hi := h.table.room.ready.hi
    rw [BitVec.toNat_add,eq,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s h.live (by rw [pos,BitVec.add_assoc]; exact loop),Control.increased _ h.live]
  refine ⟨⟨h.same ?_,?_⟩,?_⟩
  · refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [bank,Regs.get_set_ne]
  · simpa using n
  · change s.rip + (-42#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.limit
#print axioms Cursor.branch
#print axioms Stage.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
