import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterArgs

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

structure Stage (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Parsed l v u ys s where
  image : Installed c s
  base : s.reg 26 = (area l v .extended).base
  roots : Arena.Roots l v s.mem
  values : Arena.VectorAt l v .extended s.mem (Pipeline.rows v ys.toArray i)

structure Cursor (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Stage c l v u ys i s where
  index : (s.reg 24).toNat = i

def Stable (s t : CPU) :=
  bank t = bank s ∧ t.mem = s.mem ∧ t.reg 26 = s.reg 26 ∧ t.reg 23 = s.reg 23

theorem stable (k : Keep s t) (d : t.reg 26 = s.reg 26) (m : t.mem = s.mem) : Stable s t := by
  have e := k.bankEq
  obtain ⟨_,_,_,_,_,_,_,n,_⟩ := k
  exact ⟨e,m,d,n⟩

theorem Stage.same (h : Stage c l v u ys i s) (e : Stable s t) : Stage c l v u ys i t := by
  obtain ⟨eq,m,d,n⟩ := e
  have f : Impact l v (stack u) .extended s.mem t.mem :=
    ⟨fun q _ _ _ => by rw [m]⟩
  exact ⟨h.toParsed.move (Transform.update h.toHeld eq n f) f (by decide),
    Blocks.sameImage h.image m,d.trans h.base,by rw [m]; exact h.roots,by rw [m]; exact h.values⟩

theorem Cursor.same (h : Cursor c l v u ys i s) (e : Stable s t) (k : t.reg 24 = s.reg 24) :
    Cursor c l v u ys i t :=
  ⟨h.toStage.same e,(congrArg BitVec.toNat k).trans h.index⟩

theorem Cursor.ptr (h : Cursor c l v u ys i s) :
    s.reg 18 = data l.indices (.recover v) := congrArg Registers.indices h.regs

theorem Cursor.position (h : Cursor c l v u ys i s) :
    slot s = indexAddress (data l.indices (.recover v)) (i) := by
  rw [slot,h.ptr,← h.index,indexAddress,BitVec.add_comm (_ <<< _)]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl


theorem Cursor.word (h : Cursor c l v u ys i s) (lt : i < v.indices.length) :
    s.mem.read64 (slot s) = BitVec.ofNat 64 (indexValue v.indices[i]) := by
  rw [h.position]
  have e : (s.mem.read64 (indexAddress (data l.indices (.recover v)) i)).toNat =
      indexValue v.indices[i] := h.table.data.data.indicesStored.words ⟨i,lt⟩
  rw [← e,BitVec.ofNat_toNat,BitVec.setWidth_eq]

#print axioms stable
#print axioms Stage.same
#print axioms Cursor.same
#print axioms Cursor.ptr
#print axioms Cursor.position
#print axioms Cursor.word
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
