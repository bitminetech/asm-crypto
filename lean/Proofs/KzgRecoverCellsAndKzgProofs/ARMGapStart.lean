import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapUpdate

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

open Scatter (Tables)
attribute [local irreducible] move gaps present

structure Start (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) :
    Prop extends Tables c l v u ys s where
  image : Installed c s
  mapped : Mapped u.mem s.mem

def Head (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (i : Nat) (s : State) :=
  Row c l v u ys i s ∧ At c .reset s

theorem Start.beginLoop (h : Start c l v u ys s) : Head c l v u ys 0 (move .init s) := by
  obtain ⟨eq,m,n,live,ci,len,pc⟩ := init s
  have f : Impact l v (stack u) .missing s.mem (move .init s).mem :=
    ⟨fun q _ _ _ => by rw [m]⟩
  have new := h.toParsed.move (Transform.update (t := move .init s) h.toHeld eq n (live.trans h.live) f)
    f (by decide)
  have r : Frame c l v u ys (move .init s) := by
    refine ⟨new,Blocks.sameImage h.image m,?_, ?_,?_,?_⟩
    · rw [m]; exact h.mapped
    · rw [m]; exact h.roots
    · rw [m]; exact h.values
    · rw [m]; exact h.reduced
  refine ⟨⟨⟨r,Gap.empty _ _ _,?_⟩,by rw [ci]; rfl⟩,?_⟩
  · rw [len,Pipeline.gapsZero]; rfl
  · rw [At,pc,h.pc,BitVec.add_assoc]; rfl

theorem restart (h : Head c l v u ys i s) :
    Cursor c l v u ys i 0 (move .reset s) ∧ At c .test (move .reset s) := by
  obtain ⟨keep,j,pc⟩ := reset s
  have pos : s.pc = c.base + 356#64 := h.2
  refine ⟨⟨h.1.same keep,by rw [j]; rfl⟩,?_⟩
  rw [At,pc,pos,BitVec.add_assoc]
  rfl

theorem Saved.advance (h : Saved c l v u ys i s) (lt : i < 128) :
    Row c l v u ys (i+1) (move .next s) ∧
    (move .next s).pc = c.base + (if i+1 < 128 then 356#64 else 412#64) := by
  have pos : s.pc = c.base + 400#64 := h.pc
  obtain ⟨e,m,len,inc,pc⟩ := advance_effect s
  have val : (s.readReg64 .x26 + 1).toNat = i+1 := by
    rw [BitVec.toNat_add,h.ci,show (1 : BitVec 64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨h.toListAt.same e m len,by rw [inc,val]⟩,?_⟩
  rw [pc,pos,val]
  split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms Start.beginLoop
#print axioms restart
#print axioms Saved.advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
