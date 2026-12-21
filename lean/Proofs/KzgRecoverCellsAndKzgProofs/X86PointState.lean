import Proofs.KzgRecoverCellsAndKzgProofs.X86PointTick

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def Stable (s t : Cpu) := Keep s t

def other : Stage → Arena.Area
  | .times => .coefficients
  | .quotient => .reciprocals

structure Ptr (p : Stage) (l : Layout) (v : Input) (s : Cpu) : Prop where
  roots : p = .quotient → s.regs.get .rbp = (area l v .roots).base

structure StateAt (p : Stage) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Core l v u ys s where
  ptr : Ptr p l v s
  iter : index s = BitVec.ofNat 64 i
  buffers : Buffers l v ys.toArray p i (byteView s.mem)

theorem stable (h : Keep s t) : Stable s t := by
  exact h

theorem Ptr.next (a : Ptr p l v s) (h : Stable s t) : Ptr p l v t :=
  ⟨fun e => h.2.2.1.trans (a.roots e)⟩

theorem StateAt.bound (h : StateAt p l v u ys i s) : Products.Bound p l v u s i := by
  have dst : Products.dest s = (area l v (temp false)).base := by
    rw [Products.dest,h.work,Short.temp_base];rfl
  refine ⟨h.data.table.room,h.sp,?_,?_,dst⟩
  all_goals cases p <;> simp only [Products.left,Products.right,Stage.left,Stage.right,
    ← Pointwise.address,h.work,h.iter,Arena.base,Arena.offset] <;> bv_omega

theorem StateAt.preserve {a : Arena.Area} (h : StateAt p l v u ys i s)
    (fixed : Keep s t) (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) (ne : a ≠ .roots)
    : Core l v u ys t ∧ Ptr p l v t ∧ index t = BitVec.ofNat 64 i := by
  have k := Factors.fixed fixed
  refine ⟨h.toCore.update k.regs (k.live.trans h.live) f ne,h.ptr.next (stable fixed),?_⟩
  have r := h.data.table.room
  have loc := Rows.location r.space.room 8#64 (by decide)
  rw [index,k.sp,h.sp,Crypto.X86_64.byteView_read64,← h.iter,index,h.sp,Crypto.X86_64.byteView_read64]
  exact Crypto.BlsPairingCheck.keep_word (a := (stack u).body + 8#64)
    (fun q hit => f.locals r q (loc.2 q hit)) loc.1

theorem StateAt.effect {a : Arena.Area} (h : StateAt p l v u ys i s)
    (fixed : Keep s t) (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) (ne : a ≠ .roots)
    (buf : Buffers l v ys.toArray p i (byteView t.mem)) : StateAt p l v u ys i t := by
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
