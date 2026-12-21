import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointTick

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def other : Stage → Arena.Area
  | .times => .coefficients
  | .quotient => .reciprocals

structure Ptr (p : Stage) (l : Layout) (v : Input) (s : CPU) : Prop where
  roots : s.reg 19 = (area l v .roots).base
  values : s.reg 24 = (area l v .values).base
  side : s.reg 25 = (area l v (other p)).base

structure StateAt (p : Stage) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Core l v u ys s where
  ptr : Ptr p l v s
  iter : index s = BitVec.ofNat 64 i
  buffers : Buffers l v ys.toArray p i s.mem

theorem stable (h : Keep s t) : Stable s t := by
  obtain ⟨top,a,_,r,d,e,f,_,g,h,y,_,_⟩ := h
  exact ⟨by simp only [Factors.main,bank,top,a,d,e,f,y],r,g,h⟩

theorem Ptr.next (a : Ptr p l v s) (h : Stable s t) : Ptr p l v t :=
  ⟨h.2.1.trans a.roots,h.2.2.1.trans a.values,h.2.2.2.trans a.side⟩

theorem StateAt.bound (h : StateAt p l v u ys i s) : Products.Bound p l v u s i := by
  have dst : Products.dest s = (area l v (temp true)).base := by
    rw [Products.dest,h.work,Short.temp_base];rfl
  have ext : s.reg 26 = (area l v .extended).base := by
    rw [Arena.base]
    exact congrArg (fun f => f.2.2.2.2.2) h.regs
  refine ⟨h.data.table.room,h.sp,?_,?_,dst⟩
  all_goals cases p <;> simp only [Products.left,Products.right,Stage.left,Stage.right,
    ← Pointwise.address,h.iter,h.ptr.values,h.ptr.side,ext,other]

theorem StateAt.preserve {a : Arena.Area} (h : StateAt p l v u ys i s)
    (fixed : Keep s t) (f : Impact l v (stack u) a s.mem t.mem) (ne : a ≠ .roots)
    : Core l v u ys t ∧ Ptr p l v t ∧ index t = BitVec.ofNat 64 i := by
  have k := stable fixed
  refine ⟨h.toCore.update k.1 h.live f ne,h.ptr.next (stable fixed),?_⟩
  exact fixed.2.2.2.2.2.2.2.2.2.2.2.1.trans h.iter

theorem StateAt.effect {a : Arena.Area} (h : StateAt p l v u ys i s)
    (fixed : Keep s t) (f : Impact l v (stack u) a s.mem t.mem) (ne : a ≠ .roots)
    (buf : Buffers l v ys.toArray p i t.mem) : StateAt p l v u ys i t := by
  obtain ⟨core,ptr,idx⟩ := h.preserve fixed f ne
  exact ⟨core,ptr,idx,buf⟩

theorem StateAt.same (h : StateAt p l v u ys i s) (fixed : Keep s t) (mem : t.mem = s.mem) :
    StateAt p l v u ys i t := by
  apply h.effect (a := .temporary) fixed _ (by decide)
  · rw [mem];exact h.buffers
  · rw [mem];exact ⟨fun _ _ _ _ => rfl⟩

#print axioms stable
#print axioms Ptr.next
#print axioms StateAt.bound
#print axioms StateAt.preserve
#print axioms StateAt.effect
#print axioms StateAt.same
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
