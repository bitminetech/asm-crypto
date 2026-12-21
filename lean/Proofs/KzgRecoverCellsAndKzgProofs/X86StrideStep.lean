import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

attribute [local irreducible] move full sparse

structure Cursor (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  pc : s.rip = c.base + 799#64

theorem Empty.start (h : Empty c l v u ys s) : Cursor c l v u ys 0 (move .init s) := by
  obtain ⟨k,m,ix,pc⟩ := init s h.live
  refine ⟨h.toFilled.move (fixed k) m,ix,?_⟩
  rw [pc,h.pc,BitVec.add_assoc];rfl

structure Test (c : Context) (s : Cpu) : Prop extends Access c .test s where
  valid : canonical (c.base + 872#64) = true

structure Tested (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  pc : s.rip = c.base + (if i < (full v).size then 806#64 else 872#64)

theorem Cursor.step (h : Cursor c l v u ys i s) (le : i ≤ (full v).size)
    (a : Test c s) : Tested c l v u ys i (move .test s) := by
  have lim := Short.absent_size h.data.table.room.ready
  have cnt : bound s = BitVec.ofNat 64 (absent v).size := h.limit
  have sz := Short.fullSize v
  have hi : i < 2^64 := by omega
  have bound' : (absent v).size < 2^64 := by omega
  have target : canonical (s.rip + 73#64) = true := by rw [h.pc,BitVec.add_assoc];exact a.valid
  have k : FactorCall.Keep s (move .test s) := by
    rw [move,Control.branch s h.live target]
    simp only [FactorCall.Keep,and_self]
  have m : (move .test s).mem = s.mem := by rw [move,Control.branch s h.live target]
  refine ⟨h.toFilled.move (fixed k) m,?_,?_⟩
  · rw [move,Control.branch s h.live target];exact h.ix
  rw [move,Control.branch s h.live target]
  change s.rip + (if (bound s).toNat < (index s).toNat then 73#64 else 7#64) = _
  rw [cnt,h.ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt bound',
    h.pc,BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

structure Back (c : Context) (s : Cpu) : Prop extends Access c .back s where
  valid : canonical (c.base + 799#64) = true

theorem Filled.next (h : Filled l v u ys (i+1) s)
    (ix : index s = BitVec.ofNat 64 i) (pc : s.rip = c.base + 866#64)
    (a : Back c s) : Cursor c l v u ys (i+1) (Stride.move .back s) := by
  have valid : canonical (s.rip + (-67#64)) = true := by rw [pc,BitVec.add_assoc];exact a.valid
  have k : FactorCall.Keep s (Stride.move .back s) := by
    rw [Stride.move,Control.advance s h.live valid,Control.increased s h.live]
    simp (config := {decide := true}) [FactorCall.Keep,Regs.get_set_ne]
  have m : (Stride.move .back s).mem = s.mem := by rw [Stride.move,Control.advance s h.live valid,Control.increased s h.live]
  refine ⟨h.move (fixed k) m,?_,?_⟩ <;> rw [Stride.move,Control.advance s h.live valid,Control.increased s h.live]
  · simp only [index,Regs.get_set_same] at *
    rw [ix,BitVec.ofNat_add];rfl
  · change s.rip + (-67#64) = _
    rw [pc,BitVec.add_assoc];rfl

#print axioms Empty.start
#print axioms Cursor.step
#print axioms Filled.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
