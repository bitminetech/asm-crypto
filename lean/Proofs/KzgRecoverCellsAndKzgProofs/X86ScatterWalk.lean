import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterFetch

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

inductive History (c : Context) : Cpu → Log → Cpu → Prop where
  | last {s t xs} (path : Path c s xs t) : History c s xs t
  | more {s t k z xs tr ys} (pre : Path c s xs t) (copy : Move.Path c t tr k)
      (post : History c k ys z) : History c s (xs ++ tr ++ ys) z

theorem History.prepend (h : History c t tr z) (p : Path c s xs t) :
    History c s (xs ++ tr) z := by
  cases h with
  | last q => exact .last (p.append q)
  | more q m rest =>
    rw [← List.append_assoc,← List.append_assoc]
    exact .more (p.append q) m rest

def Head (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) :=
  Cursor c l v u ys i s ∧ At c .test s

def Step (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) (xs tr log : Log) (z : Cpu) :=
  ∃ t k, Path c s xs t ∧ Move.Path c t tr k ∧ Path c k log z ∧ Head c l v u ys (i+1) z

attribute [local irreducible] move

theorem walk (p : Permit c l v u ys) (q : Permit c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (lt : i < v.indices.length)
    (h : Cursor c l v u ys i s) (g : Cursor c l v w ys i t)
    (a : At c .lookup s) (b : At c .lookup t) :
    ∃ xs tr log m k, Step c l v u ys i s xs tr log m ∧ Step c l v w ys i t xs tr log k ∧
      xs.length + tr.length + log.length ≤ 2067 := by
  obtain ⟨xs,d,e,one,two⟩ := fetch p q lt h g a b
  have r := p.copy i d one.cursor lt one.move
  have f := q.copy i e two.cursor lt two.move
  have ok := fits h.table.room lt (index h.table.room.ready lt)
  obtain ⟨tr,m,k,first,second⟩ :=
    one.move.paired two.move ok r f
  obtain ⟨h₁,ix,x⟩ := one.cursor.copied lt first
  obtain ⟨g₁,iy,y⟩ := two.cursor.copied lt second
  have same := (sync h₁ g₁ (x.trans y.symm) sp (ix.trans iy.symm)).2
  have left := blockPath .back m x h₁.image (p.back _ _ h₁ x lt)
  have right := blockPath .back k y g₁.image (q.back _ _ g₁ y lt)
  rw [← same] at right
  refine ⟨xs,tr,_,_,_,⟨d,m,one.path,first.path,left,h₁.next ix x lt p.loop⟩,
    ⟨e,k,two.path,second.path,right,g₁.next iy y lt q.loop⟩,?_⟩
  have bound := one.bound
  have len := first.length
  have back := lengths .back m
  omega

#print axioms History.prepend
#print axioms walk
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
