import Proofs.KzgRecoverCellsAndKzgProofs.X86GapFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

theorem Cursor.ptr (h : Cursor c l v u ys i j s) :
    s.regs.get .rbp = data l.indices (.recover v) := congrArg Registers.indices h.regs

theorem Cursor.position (h : Cursor c l v u ys i j s) :
    slot s = indexAddress (data l.indices (.recover v)) j := by
  rw [slot,h.ptr,← h.index,indexAddress]
  congr 1
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl




theorem Cursor.decision (h : Cursor c l v u ys i j s) (lt : j < v.indices.length) :
    hit s ↔ indexValue v.indices[j] = i := by
  rw [hit,h.ci,h.position]
  have e : ((byteView s.mem).read64 (indexAddress (data l.indices (.recover v)) j)).toNat =
      indexValue v.indices[j] := h.table.data.data.indicesStored.words ⟨j,lt⟩
  rw [e]

theorem Cursor.branch (h : Cursor c l v u ys i j s) (pos : At c .test s)
    (done : canonical (c.base + 396#64) = true) :
    Cursor c l v u ys i j (move .test s) ∧
    (move .test s).rip = c.base + if j < v.indices.length then 383#64 else 396#64 := by
  change s.rip = c.base + 377#64 at pos
  have b := Control.branch s h.live (by rw [pos,BitVec.add_assoc]; exact done)
  rw [move,b]
  refine ⟨h.same ?_ rfl,?_⟩
  · repeat' constructor
  · change s.rip + (if (s.regs.get .rcx).toNat < (Control.count s).toNat then 6#64 else 19#64) = _
    rw [h.index,h.toFrame.limit,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.compare (h : Cursor c l v u ys i j s) (pos : At c .find s) (lt : j < v.indices.length)
    (done : canonical (c.base + 408#64) = true) :
    Cursor c l v u ys i j (move .find s) ∧
    (move .find s).rip = c.base + if indexValue v.indices[j] = i then 408#64 else 390#64 := by
  change s.rip = c.base + 383#64 at pos
  obtain ⟨keep,eq,pc⟩ := effect s h.live (by rw [pos,BitVec.add_assoc]; exact done)
  refine ⟨h.same keep eq,?_⟩
  rw [pc,pos]
  simp only [h.decision lt]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.next (h : Cursor c l v u ys i j s)
    (pos : At c .back s) (lt : j < v.indices.length) (loop : canonical (c.base + 377#64) = true) :
    Cursor c l v u ys i (j+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.rip = c.base + 390#64 at pos
  have n : (s.regs.get .rcx + 1#64).toNat = j+1 := by
    have hi := h.table.room.ready.hi
    rw [BitVec.toNat_add,h.index,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s h.live (by rw [pos,BitVec.add_assoc]; exact loop),Control.increased _ h.live]
  refine ⟨⟨h.toRow.same ?_,?_⟩,?_⟩
  · simp (config := {decide := true}) [Keep,Stable,bank,Regs.get_set_ne]
  · simpa using n
  · change s.rip + (-13#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.ptr
#print axioms Cursor.position
#print axioms Cursor.decision
#print axioms Cursor.branch
#print axioms Cursor.compare
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
