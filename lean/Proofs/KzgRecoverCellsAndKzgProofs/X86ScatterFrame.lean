import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterArgs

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

structure Stage (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Parsed l v u ys s where
  image : Installed c s
  base : s.flags.df = false
  roots : Arena.Roots l v (byteView s.mem)
  values : Arena.VectorAt l v .extended (byteView s.mem) (Pipeline.rows v ys.toArray i)

structure Cursor (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Stage c l v u ys i s where
  index : (s.regs.get .rdx).toNat = i

def Stable (s t : Cpu) :=
  bank t = bank s ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ t.ms = s.ms

theorem stable (k : Keep s t) (d : t.flags.df = s.flags.df) (m : t.mem = s.mem) : Stable s t := by
  have e := k.bankEq
  obtain ⟨_,_,_,_,_,_,_,live⟩ := k
  exact ⟨e,m,d,live⟩

theorem Stage.same (h : Stage c l v u ys i s) (e : Stable s t) : Stage c l v u ys i t := by
  obtain ⟨eq,m,d,live⟩ := e
  have f : Impact l v (stack u) .extended (byteView s.mem) (byteView t.mem) :=
    ⟨fun q _ _ _ => by rw [m]⟩
  exact ⟨h.toParsed.move (Transform.update h.toHeld eq (live.trans h.live) f) f (by decide),
    Blocks.sameImage h.image m,d.trans h.base,by rw [m]; exact h.roots,by rw [m]; exact h.values⟩

theorem Cursor.same (h : Cursor c l v u ys i s) (e : Stable s t) (k : t.regs.get .rdx = s.regs.get .rdx) :
    Cursor c l v u ys i t :=
  ⟨h.toStage.same e,(congrArg BitVec.toNat k).trans h.index⟩

theorem Cursor.ptr (h : Cursor c l v u ys i s) :
    s.regs.get .rbp = data l.indices (.recover v) := congrArg Registers.indices h.regs

theorem Cursor.position (h : Cursor c l v u ys i s) :
    slot s = indexAddress (data l.indices (.recover v)) (i) := by
  rw [slot,h.ptr,← h.index,indexAddress]
  congr 1
  rw [Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl



theorem Cursor.word (h : Cursor c l v u ys i s) (lt : i < v.indices.length) :
    s.mem.readSize .q (slot s) = BitVec.ofNat 64 (indexValue v.indices[i]) := by
  rw [h.position]
  have e : ((byteView s.mem).read64 (indexAddress (data l.indices (.recover v)) i)).toNat =
      indexValue v.indices[i] := h.table.data.data.indicesStored.words ⟨i,lt⟩
  rw [← e,BitVec.ofNat_toNat,BitVec.setWidth_eq,byteView_read64]

#print axioms stable
#print axioms Stage.same
#print axioms Cursor.same
#print axioms Cursor.ptr
#print axioms Cursor.position
#print axioms Cursor.word
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
