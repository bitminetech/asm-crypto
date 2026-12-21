import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterFetch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

inductive History (c : Context) : State → Log → State → Prop where
  | last {s t xs} (path : Path c s xs t) : History c s xs t
  | more {s t k z xs tr ys} (pre : Path c s xs t) (copy : Path c t tr k)
      (post : History c k ys z) : History c s (xs ++ tr ++ ys) z

theorem History.prepend (h : History c t tr z) (p : Path c s xs t) :
    History c s (xs ++ tr) z := by
  cases h with
  | last q => exact .last (p.append q)
  | more q m rest =>
    rw [← List.append_assoc,← List.append_assoc]
    exact .more (p.append q) m rest

def Head (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) :=
  Cursor c l v u ys i s ∧ At c .test s

def Step (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) (xs tr log : Log) (z : State) :=
  ∃ t k, Path c s xs t ∧ Path c t tr k ∧ Path c k log z ∧ Head c l v u ys (i+1) z

attribute [local irreducible] move

theorem walk (p : Permit c l v u ys) (q : Permit c l v w ys)
    (sp : u.sp = w.sp) (lt : i < v.indices.length)
    (h : Cursor c l v u ys i s) (g : Cursor c l v w ys i t)
    (a : At c .lookup s) (b : At c .lookup t) :
    ∃ xs tr log m k, Step c l v u ys i s xs tr log m ∧ Step c l v w ys i t xs tr log k ∧
      xs.length + tr.length + log.length ≤ 2067 := by
  obtain ⟨xs,d,e,one,two⟩ := fetch p q sp lt h g a b
  have r := p.copy i d one.cursor lt one.move
  have f := q.copy i e two.cursor lt two.move
  obtain ⟨tr,m,k,first,second⟩ :=
    one.move.paired two.move r f (one.cursor.toHeld.stackEq two.cursor.toHeld sp)
  obtain ⟨h₁,ix,x⟩ := one.cursor.copied lt first
  obtain ⟨g₁,iy,y⟩ := two.cursor.copied lt second
  have same := (sync h₁ g₁ (x.trans y.symm) sp (ix.trans iy.symm)).2
  have left := blockPath .back m x h₁.image (p.back _ _ h₁ x lt)
  have right := blockPath .back k y g₁.image (q.back _ _ g₁ y lt)
  rw [← same] at right
  refine ⟨xs,tr,_,_,_,⟨d,m,one.path,first.path,left,h₁.next ix x lt⟩,
    ⟨e,k,two.path,second.path,right,g₁.next iy y lt⟩,?_⟩
  have bound := one.bound
  have len := first.length
  have back := lengths .back m
  omega

#print axioms History.prepend
#print axioms walk
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
