import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStrideTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

attribute [local irreducible] move full sparse

structure Cursor (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  pc : s.pc = c.base + 682#64

theorem Empty.start (h : Empty c l v u ys s) : Cursor c l v u ys 0 (move .init s) := by
  obtain ⟨k,m,ix,pc⟩ := init s
  refine ⟨h.toFilled.move (fixed k) m,ix,?_⟩
  rw [pc,h.pc,BitVec.add_assoc];rfl

structure Test (c : Context) (s : CPU) : Prop extends Access c .test s where

structure Tested (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  pc : s.pc = c.base + (if i < (full v).size then 686#64 else 726#64)

theorem Cursor.step (h : Cursor c l v u ys i s) (le : i ≤ (full v).size)
    (_a : Test c s) : Tested c l v u ys i (move .test s) := by
  have lim := Short.absent_size h.data.table.room.ready
  have cnt : bound s = BitVec.ofNat 64 (absent v).size := h.limit
  have sz := Short.fullSize v
  have hi : i < 2^64 := by omega
  have bound' : (absent v).size < 2^64 := by omega
  obtain ⟨k,m,ix,pc⟩ := branch s
  refine ⟨h.toFilled.move (fixed k) m,ix.trans h.ix,?_⟩
  rw [pc]
  rw [cnt,h.ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt bound',
    h.pc,BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

structure Back (c : Context) (s : CPU) : Prop extends Access c .back s where

theorem Filled.next (h : Filled l v u ys (i+1) s)
    (ix : index s = BitVec.ofNat 64 i) (pc : s.pc = c.base + 722#64)
    (_a : Back c s) : Cursor c l v u ys (i+1) (Stride.move .back s) := by
  obtain ⟨k,m,j,pos⟩ := advance s
  refine ⟨h.move (fixed k) m,?_,?_⟩
  · rw [j,ix,BitVec.ofNat_add];rfl
  · rw [pos,pc,BitVec.add_assoc];rfl

#print axioms Empty.start
#print axioms Cursor.step
#print axioms Filled.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
