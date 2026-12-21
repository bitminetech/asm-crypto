import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderWalk
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderFailure

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

structure Access (c : Context) (l : Layout) (v : Input) (u : CPU) : Prop where
  permit : Permit c l v u
  leave : ∀ t, Failure c l v u t → Blocks.Allowed c .restore t

structure Ordered (c : Context) (l : Layout) (v : Input) (u s : CPU) : Prop extends Frame c l v u s where
  valid : Ready v
  pc : s.pc = c.base + 142#64

attribute [local irreducible] move Blocks.returned

theorem rejected (p : Access c l v u) (q : Access c l v w)
    (h : End c l v u w true s t) (bad : remaining v 0 = true)
    (sp : u.reg 2 = w.reg 2) :
    ∃ a b xs, Path c s xs a ∧ Path c t xs b ∧ xs.length ≤ 17 ∧
      (Blocks.Stopped u a v ∧ Blocks.Stopped w b v) := by
  obtain ⟨f,g,r,z⟩ := h
  have left : At c .reject s := r
  have right : At c .reject t := z.trans r
  have first := blockPath _ _ left f.image (p.permit.errorCode _ f left)
  have second := blockPath _ _ right g.image (q.permit.errorCode _ g right)
  have same := (edges z.symm).2
  rw [← same] at second
  obtain ⟨j,d,e⟩ := report f left
  obtain ⟨k,m,n⟩ := report g right
  have ref := (finish f.ready).1 bad
  have a : Failure c l v u (move .reject s) := ⟨j,ref,d,e⟩
  have b : Failure c l v w (move .reject t) := ⟨k,ref,m,n⟩
  have x := a.path (p.leave _ a)
  have y := b.path (q.leave _ b)
  rw [← a.trace b sp] at y
  refine ⟨_,_,_,first.append x,second.append y,?_,a.done,b.done⟩
  have n : (blockLog .reject s).length ≤ 2 := lengths .reject _
  rw [List.length_append,Blocks.returnCost]
  omega

theorem paired (p : Access c l v u) (q : Access c l v w)
    (h : Passed c l v u s) (g : Passed c l v w t)
    (sp : u.reg 2 = w.reg 2) :
    ∃ a b xs, Path c s xs a ∧ Path c t xs b ∧ xs.length ≤ 9 * v.indices.length + 19 ∧
      ((Blocks.Stopped u a v ∧ Blocks.Stopped w b v) ∨ (Ordered c l v u a ∧ Ordered c l v w b)) := by
  obtain ⟨a,b,xs,left,right,len,out⟩ := walk p.permit q.permit h g
  cases bad : remaining v 0 with
  | false =>
    rw [bad] at out
    obtain ⟨x,y,d,e⟩ := out
    have ok := (finish x.ready).2 bad
    exact ⟨_,_,_,left,right,by omega,.inr ⟨⟨x,ok,d⟩,⟨y,ok,e.trans d⟩⟩⟩
  | true =>
    rw [bad] at out
    obtain ⟨r,z,ys,m,n,cost,done⟩ := rejected p q out bad sp
    exact ⟨_,_,_,left.append m,right.append n,by rw [List.length_append];omega,.inl done⟩

#print axioms rejected
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
