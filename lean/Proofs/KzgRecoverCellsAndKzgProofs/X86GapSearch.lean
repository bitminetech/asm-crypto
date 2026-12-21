import Proofs.KzgRecoverCellsAndKzgProofs.X86GapInner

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

attribute [local irreducible] move present

def Result (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i j : Nat) (s : Cpu) :=
  Row c l v u ys i s ∧ At c (if present v i j then .next else .save) s

theorem search {j : Nat} {s t : Cpu}
    (p : Rights c l v u ys) (q : Rights c l v w ys) (sp : u.regs.get .rsp = w.regs.get .rsp)
    (bound : i < 128) (le : j ≤ v.indices.length)
    (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (a : At c .test s) (b : At c .test t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ Result c l v u ys i j m ∧
      Result c l v w ys i j n ∧ xs.length ≤ 12 * (v.indices.length - j) + 4 := by
  have same := (labels h g (a.trans b.symm) sp).1
  have one := blockPath .test s a h.image (p.test _ _ _ h a bound le)
  have two := blockPath .test t b g.image (q.test _ _ _ g b bound le)
  rw [← same] at two
  obtain ⟨h₁,x⟩ := h.branch a p.save
  obtain ⟨g₁,y⟩ := g.branch b q.save
  have small := lengths .test s
  by_cases lt : j < v.indices.length
  case neg =>
    rw [if_neg lt] at x y
    simp only [Result,Gap.last (Nat.le_of_not_lt lt),Bool.false_eq_true,if_false]
    exact ⟨_,_,_,one,two,⟨h₁.toRow,x⟩,⟨g₁.toRow,y⟩,by omega⟩
  rw [if_pos lt] at x y
  have r := p.find _ _ _ h₁ x bound lt
  have d := q.find _ _ _ g₁ y bound lt
  have mac := compare_trace h₁ g₁ (x.trans y.symm)
  have first := blockPath .find _ x h₁.image r
  have second := blockPath .find _ y g₁.image d
  rw [← mac] at second
  obtain ⟨h₂,x'⟩ := h₁.compare x lt p.next
  obtain ⟨g₂,y'⟩ := g₁.compare y lt q.next
  have l := lengths .find (move .test s)
  by_cases eq : indexValue v.indices[j] = i
  · rw [if_pos eq] at x' y'
    simp only [Result,Gap.found lt eq,if_true]
    exact ⟨_,_,_,one.append first,two.append second,⟨h₂.toRow,x'⟩,⟨g₂.toRow,y'⟩,
      by rw [List.length_append]; omega⟩
  rw [if_neg eq] at x' y'
  have same' := (labels h₂ g₂ (x'.trans y'.symm) sp).2
  have left := blockPath .back _ x' h₂.image (p.back _ _ _ h₂ x' bound lt)
  have right := blockPath .back _ y' g₂.image (q.back _ _ _ g₂ y' bound lt)
  rw [← same'] at right
  obtain ⟨h₃,ax⟩ := h₂.next x' lt p.loop
  obtain ⟨g₃,ay⟩ := g₂.next y' lt q.loop
  obtain ⟨xs,m,n,a₁,b₁,ha,hb,len⟩ := search p q sp bound (j := j+1) lt h₃ g₃ ax ay
  simp only [Result,Gap.skip lt eq] at ha hb ⊢
  refine ⟨_,m,n,((one.append first).append left).append a₁,
    ((two.append second).append right).append b₁,ha,hb,?_⟩
  have sz := lengths .back (move .find (move .test s))
  simp only [List.length_append]
  omega
termination_by v.indices.length - j
decreasing_by omega

#print axioms search
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
