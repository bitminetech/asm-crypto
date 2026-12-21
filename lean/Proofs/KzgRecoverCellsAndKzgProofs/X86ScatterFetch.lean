import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterPermit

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


structure Prepared (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (lt : i < v.indices.length) (s : Cpu) (xs : Log) (t : Cpu) : Prop where
  path : Path c s xs t
  bound : xs.length ≤ 12
  cursor : Cursor c l v u ys i t
  move : Move.Cursor .cell c (start l v i) (stop l v (indexValue v.indices[i])) 2048 t

theorem fetch (p : Permit c l v u ys) (q : Permit c l v w ys)
    (lt : i < v.indices.length)
    (h : Cursor c l v u ys i s) (g : Cursor c l v w ys i t)
    (a : At c .lookup s) (b : At c .lookup t) :
    ∃ xs m k, Prepared c l v u ys i lt s xs m ∧ Prepared c l v w ys i lt t xs k := by
  have r := p.lookup i s h a lt
  have d := q.lookup i t g b lt
  have same := read_trace h g (a.trans b.symm)
  have aa : Path c s (blockLog .lookup s) (found s) := replay .lookup _ a h.image r
  have bb : Path c t (blockLog .lookup t) (found t) := replay .lookup _ b g.image d
  obtain ⟨h₁,x,v₁⟩ := h.load a lt
  obtain ⟨g₁,y,v₂⟩ := g.load b lt
  have ds : blockLog .args (found s) = blockLog .args (found t) :=
    args_trace _ _ h₁.live g₁.live (x.trans y.symm)
  have ab : Path c (found s) (blockLog .args (found s)) (args (found s)) :=
    replay .args _ x h₁.image (p.args i _ h₁ x lt)
  have ba : Path c (found t) (blockLog .args (found t)) (args (found t)) :=
    replay .args _ y g₁.image (q.args i _ g₁ y lt)
  rw [← same] at bb
  rw [← ds] at ba
  have le := Nat.add_le_add (lengths .lookup s) (lengths .args (found s))
  obtain ⟨m,j⟩ := h₁.setup x lt v₁
  obtain ⟨k,z⟩ := g₁.setup y lt v₂
  exact ⟨_,_,_,⟨aa.append ab,by rw [List.length_append]; exact le,m,j⟩,
    ⟨bb.append ba,by rw [List.length_append]; exact le,k,z⟩⟩

#print axioms fetch
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
