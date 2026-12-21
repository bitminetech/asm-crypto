import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderLabels
import Proofs.KzgRecoverCellsAndKzgProofs.OrderLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

def Head (c : Context) (l : Layout) (v : Input) (u w : Cpu) (i : Nat) (s t : Cpu) :=
  Cursor c l v u i s ∧ Cursor c l v w i t ∧ At c .test s ∧ At c .test t

def End (c : Context) (l : Layout) (v : Input) (u w : Cpu) (bad : Bool) (s t : Cpu) :=
  Frame c l v u s ∧ Frame c l v w t ∧
    s.rip = c.base + (if bad then 1421#64 else 173#64) ∧ t.rip = s.rip

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

theorem blockPath (b : Block) (s : Cpu) (pos : At c b s)
    (image : Installed c s) (grant : Grants c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s pos image grant

attribute [local irreducible] move

def machine (p : Permit c l v u) (q : Permit c l v w)
    (sp : u.regs.get .rsp = w.regs.get .rsp) : Loop Cpu Crypto.X86_64.Event v where
  path := Path c
  head := Head c l v u w
  stop := End c l v u w
  append := fun x y => x.append y
  step := by
    intro i s t pair valid
    obtain ⟨h,g,left,right⟩ := pair
    have pos : s.rip = t.rip := left.trans right.symm
    have same := (Cursor.logs h g pos (h.top g.toFrame sp)).1
    have a : Path c s (blockLog .test s) (move .test s) :=
      blockPath _ _ left h.image (p.test _ _ h left valid)
    have b : Path c t (blockLog .test t) (move .test t) :=
      blockPath _ _ right g.image (q.test _ _ g right valid)
    rw [← same] at b
    obtain ⟨h₁,x⟩ := h.branch p left
    obtain ⟨g₁,y⟩ := g.branch q right
    have n : (blockLog .test s).length ≤ 2 := lengths .test s
    by_cases more : i+1 < v.indices.length
    case neg =>
      rw [if_neg more] at x y
      refine ⟨_,_,_,a,b,by omega,.inl ?_⟩
      rw [orderDone (Nat.le_of_not_lt more)]
      exact ⟨h₁.toFrame,g₁.toFrame,x,y.trans x.symm⟩
    rw [if_pos more] at x y
    have logs := Cursor.observe h₁ g₁ (x.trans y.symm)
    have d : Path c (move .test s) (blockLog .compare (move .test s)) (move .compare (move .test s)) :=
      blockPath _ _ x h₁.image (p.read _ _ h₁ x more)
    have e : Path c (move .test t) (blockLog .compare (move .test t)) (move .compare (move .test t)) :=
      blockPath _ _ y g₁.image (q.read _ _ g₁ y more)
    rw [← logs] at e
    obtain ⟨h₂,r⟩ := h₁.look p x more
    obtain ⟨g₂,z⟩ := g₁.look q y more
    have m : (blockLog .compare (move .test s)).length ≤ 5 := lengths .compare _
    by_cases bad : descends v i
    · rw [if_pos bad] at r z
      refine ⟨_,_,_,a.append d,b.append e,by rw [List.length_append]; omega,.inl ?_⟩
      rw [orderStep more,decide_eq_true bad,Bool.true_or]
      exact ⟨h₂.toFrame,g₂.toFrame,r,z.trans r.symm⟩
    rw [if_neg bad] at r z
    have eq := (Cursor.logs h₂ g₂ (r.trans z.symm) (h₂.top g₂.toFrame sp)).2
    have f : Path c _ (blockLog .back (move .compare (move .test s)))
        (move .back (move .compare (move .test s))) := blockPath _ _ r h₂.image (p.back _ _ h₂ r more)
    have k : Path c _ (blockLog .back (move .compare (move .test t)))
        (move .back (move .compare (move .test t))) := blockPath _ _ z g₂.image (q.back _ _ g₂ z more)
    rw [← eq] at k
    obtain ⟨hs,ls⟩ := h₂.next p r more
    obtain ⟨gs,rs⟩ := g₂.next q z more
    have j : (blockLog .back (move .compare (move .test s))).length ≤ 2 := lengths .back _
    refine ⟨_,_,_,(a.append d).append f,(b.append e).append k,?_,.inr ⟨more,?_,hs,gs,ls,rs⟩⟩
    · rw [List.length_append,List.length_append]; omega
    · rw [orderStep more,decide_eq_false bad,Bool.false_or]

#print axioms blockPath
#print axioms machine
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
