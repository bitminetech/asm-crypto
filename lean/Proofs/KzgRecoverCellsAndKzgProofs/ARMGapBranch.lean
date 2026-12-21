import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

theorem Cursor.ptr (h : Cursor c l v u ys i j s) :
    s.readReg64 .x20 = data l.indices (.recover v) := congrArg Registers.indices h.regs

theorem Cursor.position (h : Cursor c l v u ys i j s) :
    slot s = indexAddress (data l.indices (.recover v)) j := by
  rw [slot,h.ptr,← h.index,indexAddress]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl



theorem Cursor.decision (h : Cursor c l v u ys i j s) (lt : j < v.indices.length) :
    hit s ↔ indexValue v.indices[j] = i := by
  rw [hit,h.ci,h.position]
  have e : (s.mem.read64 (indexAddress (data l.indices (.recover v)) j)).toNat =
      indexValue v.indices[j] := h.table.data.data.indicesStored.words ⟨j,lt⟩
  rw [e]

theorem Cursor.branch (h : Cursor c l v u ys i j s) (pos : At c .test s) :
    Cursor c l v u ys i j (move .test s) ∧
    (move .test s).pc = c.base + if j < v.indices.length then 368#64 else 388#64 := by
  change s.pc = c.base + 360#64 at pos
  have b := Control.branch s
  rw [move,b]
  refine ⟨h.same ?_ rfl,?_⟩
  · repeat' constructor
  · change s.pc + (if (s.readReg64 .x9).toNat < (s.readReg64 .x25).toNat then 8#64 else 28#64) = _
    rw [h.index,h.toFrame.limit,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.compare (h : Cursor c l v u ys i j s) (pos : At c .find s) (lt : j < v.indices.length)
    (hi : s.mem.canRead (slot s) 8 = true) :
    Cursor c l v u ys i j (move .find s) ∧
    (move .find s).pc = c.base + if indexValue v.indices[j] = i then 400#64 else 380#64 := by
  change s.pc = c.base + 368#64 at pos
  obtain ⟨keep,eq,pc⟩ := effect s hi
  refine ⟨h.same keep eq,?_⟩
  rw [pc,pos]
  simp only [h.decision lt]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.next (h : Cursor c l v u ys i j s)
    (pos : At c .back s) (lt : j < v.indices.length) :
    Cursor c l v u ys i (j+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.pc = c.base + 380#64 at pos
  have n : (s.readReg64 .x9 + 1#64).toNat = j+1 := by
    have hi := h.table.room.ready.hi
    rw [BitVec.toNat_add,h.index,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s]
  refine ⟨⟨h.toRow.same ?_,?_⟩,?_⟩
  · repeat' constructor
  · exact n
  · change s.pc + (-20#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.ptr
#print axioms Cursor.position
#print axioms Cursor.decision
#print axioms Cursor.branch
#print axioms Cursor.compare
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
