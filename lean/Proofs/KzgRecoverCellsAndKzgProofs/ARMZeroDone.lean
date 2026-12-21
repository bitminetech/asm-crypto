import Proofs.KzgRecoverCellsAndKzgProofs.ZeroBuffer
import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : State}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

structure Rights (site : Site) (c : Context) (q : Address) (s : State) : Prop where
  image : Installed c s
  writable : supply c 16384 (setup site s)

theorem Rights.enter (h : Rights .extended c (area l v .extended).base s)
    (r : Rooted c l v u ys s) : Start .extended c (area l v .extended).base s := by
  refine ⟨r.pc,h.image,?_,r.live,h.writable⟩
  rw [r.toHeld.bindings.work,Arena.base]
  rfl

structure Empty (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (t : State) : Prop extends Parsed l v u ys t where
  pc : t.pc = c.base + 264#64
  image : Installed c t
  base : t.readReg64 .x28 = (area l v .extended).base
  roots : Arena.Roots l v t.mem
  values : Arena.VectorAt l v .extended t.mem (Pipeline.rows v ys.toArray 0)

theorem Run.cleared (h : Run site c (area l v site.area).base s xs log t)
    (r : Table.Room l v (stack u)) :
    Impact l v (stack u) site.area s.mem t.mem ∧
    Arena.VectorAt l v site.area t.mem Pipeline.empty :=
  Arena.cleared h.effect.2.2.2 r (by cases site <;> rfl)

theorem Run.empty (h : Run .extended c (area l v .extended).base s xs log t)
    (r : Rooted c l v u ys s) : Empty c l v u ys t := by
  obtain ⟨keep,pc,base,_⟩ := h.effect
  have room := r.table.room
  obtain ⟨frame,values⟩ := h.cleared room
  refine ⟨r.toParsed.advance keep frame (by decide),pc,h.image,base,
    frame.roots room (by decide) r.roots,?_⟩
  rw [Pipeline.rowsZero]
  exact values

theorem Rights.paired (a : Rights .extended c (area l v .extended).base s)
    (b : Rights .extended c (area l v .extended).base t)
    (h : Rooted c l v u ys s) (g : Rooted c l v w ys t) (sp : u.sp = w.sp) :
    ∃ xs log m n, Run .extended c (area l v .extended).base s xs log m ∧
      Run .extended c (area l v .extended).base t xs log n ∧
      Empty c l v u ys m ∧ Empty c l v w ys n := by
  obtain ⟨xs,log,m,n,one,two⟩ := (a.enter h).paired (b.enter g) (h.toHeld.stackEq g.toHeld sp)
  exact ⟨xs,log,m,n,one,two,one.empty h,two.empty g⟩

#print axioms Rights.enter
#print axioms Run.cleared
#print axioms Run.empty
#print axioms Rights.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
