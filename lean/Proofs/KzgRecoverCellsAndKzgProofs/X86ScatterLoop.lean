import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterWalk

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

def End (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :=
  Stage c l v u ys v.indices.length s ∧ s.rip = c.base + 322#64

attribute [local irreducible] move

theorem paired {i : Nat} {s t : Cpu} (p : Permit c l v u ys) (q : Permit c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (le : i ≤ v.indices.length)
    (left : Head c l v u ys i s) (right : Head c l v w ys i t) :
    ∃ xs m k, History c s xs m ∧ History c t xs k ∧ End c l v u ys m ∧ End c l v w ys k ∧
      xs.length ≤ 2073 * (v.indices.length - i) + 6 := by
  obtain ⟨h,a⟩ := left
  obtain ⟨g,b⟩ := right
  have same := (sync h.toStage g.toStage (a.trans b.symm) sp (h.index.trans g.index.symm)).1
  have r := blockPath .test s a h.image (p.test _ _ h a le)
  have d := blockPath .test t b g.image (q.test _ _ g b le)
  rw [← same] at d
  obtain ⟨h₁,x⟩ := h.branch a p.done
  obtain ⟨g₁,y⟩ := g.branch b q.done
  have small := lengths .test s
  by_cases lt : i < v.indices.length
  case neg =>
    rw [if_neg lt] at x y
    have eq := Nat.le_antisymm le (Nat.le_of_not_lt lt)
    subst i
    exact ⟨_,_,_,.last r,.last d,⟨h₁.toStage,x⟩,⟨g₁.toStage,y⟩,by omega⟩
  rw [if_pos lt] at x y
  obtain ⟨ax,bs,ds,m,k,one,two,n⟩ := walk p q sp lt h₁ g₁ x y
  obtain ⟨_,_,a₁,a₂,a₃,aa⟩ := one
  obtain ⟨_,_,b₁,b₂,b₃,bb⟩ := two
  obtain ⟨cs,e,f,l₁,l₂,z₁,z₂,bound⟩ := paired p q sp (i := i+1) lt aa bb
  refine ⟨_,e,f,.more (r.append a₁) a₂ (l₁.prepend a₃),
    .more (d.append b₁) b₂ (l₂.prepend b₃),z₁,z₂,?_⟩
  simp only [List.length_append]
  omega
termination_by v.indices.length - i
decreasing_by omega

#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
