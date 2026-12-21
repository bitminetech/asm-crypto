import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

def move (b : Block) (s : CPU) := execute (code b) s
def blockLog (b : Block) (s : CPU) := observations (code b) s

def At (c : Context) (b : Block) (s : CPU) :=
  s.pc = c.base + BitVec.ofNat 64 (offset b)

theorem Cursor.limit (h : Cursor c l v u ys i s) :
    (s.reg 23).toNat = v.indices.length := by
  exact h.size.trans h.table.room.ready.lengths

theorem Cursor.branch (h : Cursor c l v u ys i s) (pos : At c .test s) :
    Cursor c l v u ys i (move .test s) ∧
    (move .test s).pc = c.base + if i < v.indices.length then 232#64 else 280#64 := by
  change s.pc = c.base + 228#64 at pos
  have b := Control.branch s
  rw [move,b]
  refine ⟨h.same ?_ rfl,?_⟩
  · repeat' constructor
  · change s.pc + (if (s.reg 24).toNat < (s.reg 23).toNat then 4#64 else 52#64) = _
    rw [h.index,h.limit,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Stage.next (h : Stage c l v u ys (i+1) s)
    (eq : (s.reg 24).toNat = i) (pos : At c .back s) (lt : i < v.indices.length) :
    Cursor c l v u ys (i+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.pc = c.base + 276#64 at pos
  have n : (s.reg 24 + 1#64).toNat = i+1 := by
    have hi := h.table.room.ready.hi
    rw [BitVec.toNat_add,eq,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s]
  refine ⟨⟨h.same ?_,?_⟩,?_⟩
  · simp (config := {decide := true}) [Stable,bank,CPU.put,CPU.reg]
  · simpa [CPU.put,CPU.reg] using n
  · change s.pc + (-48#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.limit
#print axioms Cursor.branch
#print axioms Stage.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
