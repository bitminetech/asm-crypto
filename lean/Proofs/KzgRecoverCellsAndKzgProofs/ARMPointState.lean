import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointTick

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def other : Stage → Arena.Area
  | .times => .coefficients
  | .quotient => .reciprocals

structure Ptr (p : Stage) (l : Layout) (v : Input) (s : State) : Prop where
  ext : s.readReg64 .x26 = (area l v .extended).base
  side : s.readReg64 .x27 = (area l v (other p)).base
  values : s.readReg64 .x28 = (area l v .values).base

structure StateAt (p : Stage) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) : Prop extends Core l v u ys s where
  ptr : Ptr p l v s
  iter : index s = BitVec.ofNat 64 i
  buffers : Buffers l v ys.toArray p i s.mem

theorem stable (h : Keep s t) : Stable s t := by
  obtain ⟨top,a,_,_,d,e,f,_,y,z,w,status⟩ := h
  exact ⟨by simp only [Factors.main,bank,top,a,d,e,f],y,z,w,status⟩

theorem Ptr.next (a : Ptr p l v s) (h : Stable s t) : Ptr p l v t :=
  ⟨h.2.1.trans a.ext,h.2.2.1.trans a.side,h.2.2.2.1.trans a.values⟩

theorem StateAt.bound (h : StateAt p l v u ys i s) : Products.Bound p l v u s i := by
  have dst : Products.dest s = (area l v (temp false)).base := by
    rw [Products.dest,h.work,Short.temp_base];rfl
  refine ⟨h.data.table.room,h.sp,?_,?_,dst⟩
  all_goals cases p <;> simp only [Products.left,Products.right,Stage.left,Stage.right,
    ← Pointwise.address,h.iter,h.ptr.values,h.ptr.side,h.ptr.ext,other]

theorem StateAt.preserve {a : Arena.Area} (h : StateAt p l v u ys i s)
    (fixed : Keep s t) (f : Impact l v (stack u) a s.mem t.mem) (ne : a ≠ .roots)
    : Core l v u ys t ∧ Ptr p l v t ∧ index t = BitVec.ofNat 64 i := by
  have k := stable fixed
  refine ⟨h.toCore.update k.1 (k.2.2.2.2.trans h.live) f ne,h.ptr.next (stable fixed),?_⟩
  exact fixed.2.2.2.2.2.2.2.1.trans h.iter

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
