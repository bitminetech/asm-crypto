import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

open Clear (Start Run Rights)

abbrev Z (l : Layout) (v : Input) := (area l v .coefficients).base

theorem enter (a : Rights .coefficients c (Z l v) s) (h : Frame l v u ys s)
    (pc : s.rip = c.base + 781#64) : Start .coefficients c (Z l v) s := by
  refine ⟨pc,a.image,?_,h.live,a.df,a.rights,a.fetch,a.write⟩
  rw [h.work,Z,Arena.base];rfl

structure Empty (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (t : Cpu) : Prop extends Filled l v u ys 0 t where
  pc : t.rip = c.base + 797#64
  image : Installed c t

theorem empty (a : Run .coefficients c (Z l v) s xs log t) (h : Frame l v u ys s) :
    Empty c l v u ys t := by
  obtain ⟨keep,pc,_,data⟩ := a.effect
  have k : Same s t := by
    refine ⟨?_,keep.2.2.2.2.2.2.2⟩
    rw [Factors.main,keep.bankEq];rfl
  obtain ⟨out,values⟩ := Arena.cleared (a := .coefficients) data h.data.table.room rfl
  exact ⟨⟨h.update k out,by rw [Short.sparseZero];exact values⟩,pc,a.image⟩

theorem paired (a : Rights .coefficients c (Z l v) s) (b : Rights .coefficients c (Z l v) t)
    (h : Frame l v u ys s) (k : Frame l v w ys t)
    (pc : s.rip = c.base + 781#64) (other : t.rip = c.base + 781#64)
    (_st : (stack u).body = (stack w).body) :
    ∃ xs log m n, Run .coefficients c (Z l v) s xs log m ∧ Run .coefficients c (Z l v) t xs log n ∧
      Empty c l v u ys m ∧ Empty c l v w ys n := by
  obtain ⟨xs,log,m,n,left,right⟩ := (enter a h pc).paired (enter b k other)
  exact ⟨xs,log,m,n,left,right,empty left h,empty right k⟩

#print axioms enter
#print axioms empty
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
