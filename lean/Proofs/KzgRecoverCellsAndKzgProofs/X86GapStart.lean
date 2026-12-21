import Proofs.KzgRecoverCellsAndKzgProofs.X86GapUpdate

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

open Scatter (Tables)
attribute [local irreducible] move gaps present

structure Start (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :
    Prop extends Tables c l v u ys s where
  image : Installed c s

def Head (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat) (s : Cpu) :=
  Row c l v u ys i s ∧ At c .reset s

theorem Start.beginLoop (h : Start c l v u ys s) : Head c l v u ys 0 (move .init s) := by
  obtain ⟨eq,m,live,ci,len,pc⟩ := init s h.live
  have f : Impact l v (stack u) .missing (byteView s.mem) (byteView (move .init s).mem) :=
    ⟨fun q _ _ _ => by rw [m]⟩
  have new := h.toParsed.move (Transform.update (t := move .init s) h.toHeld eq (live.trans h.live) f)
    f (by decide)
  have r : Frame c l v u ys (move .init s) := by
    refine ⟨new,Blocks.sameImage h.image m,?_,?_,?_⟩
    · rw [m]; exact h.roots
    · rw [m]; exact h.values
    · rw [m]; exact h.reduced
  refine ⟨⟨⟨r,Gap.empty _ _ _,?_⟩,by rw [ci]; rfl⟩,?_⟩
  · rw [len,Pipeline.gapsZero]; rfl
  · rw [At,pc,h.pc,BitVec.add_assoc]; rfl

theorem restart (h : Head c l v u ys i s) :
    Cursor c l v u ys i 0 (move .reset s) ∧ At c .test (move .reset s) := by
  obtain ⟨keep,j,pc⟩ := reset s h.1.live
  have pos : s.rip = c.base + 375#64 := h.2
  refine ⟨⟨h.1.same keep,by rw [j]; rfl⟩,?_⟩
  rw [At,pc,pos,BitVec.add_assoc]
  rfl

theorem Saved.advance (h : Saved c l v u ys i s) (lt : i < 128)
    (ok : canonical (c.base + 375#64) = true) :
    Row c l v u ys (i+1) (move .next s) ∧
    (move .next s).rip = c.base + (if i+1 < 128 then 375#64 else 421#64) := by
  have pos : s.rip = c.base + 408#64 := h.pc
  obtain ⟨e,m,len,inc,pc⟩ := advance_effect s h.live (by rw [pos,BitVec.add_assoc]; exact ok)
  have val : (s.regs.get .rdx + 1).toNat = i+1 := by
    rw [BitVec.toNat_add,h.ci,show (1 : BitVec 64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨h.toListAt.same e m len,by rw [inc,val]⟩,?_⟩
  rw [pc,pos,val]
  split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms Start.beginLoop
#print axioms restart
#print axioms Saved.advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
