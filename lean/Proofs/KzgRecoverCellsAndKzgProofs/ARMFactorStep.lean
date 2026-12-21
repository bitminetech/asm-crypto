import Proofs.KzgRecoverCellsAndKzgProofs.ARMFactorWrite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

variable {l : Layout} {v : Input} {c : Context} {s t u w : State} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

theorem Bound.keep {a : Arena.Area} (b : Bound l v u s i) (k : Keep s t)
    (_f : Impact l v (stack u) a s.mem t.mem) :
    Bound l v u t i := by
  obtain ⟨top,_,_,r,wk,_,_,_,_,j,p,_⟩ := k
  exact ⟨b.room,top.trans b.sp,wk.trans b.work,r.trans b.root,j.trans b.index,p.trans b.ptr⟩

open Short (Partial Holds scalar)
open Factor (coeff product)

structure Current (l : Layout) (v : Input) (u : State) (p : Array Fr) (x : Fr)
    (i : Nat) (s : State) : Prop extends Bound l v u s i where
  size : p.size ≤ 64
  index_lt : i < p.size
  factor : residue s.mem (area l v .factor).base = encodeValue x
  digits : Partial l v p x i s.mem

structure Scaled (l : Layout) (v : Input) (u : State) (p : Array Fr) (x : Fr)
    (i : Nat) (s : State) : Prop extends Current l v u p x i s where
  result : residue s.mem (area l v (temp false)).base = encodeValue (coeff p i * x)

variable {p : Array Fr}

theorem Product.Ran.scale {zero : Bool} {j : Product.Site zero c s} (h : Product.Ran j xs log t)
    (b : Current l v u p x i s) (last : zero = true → i = 0) :
    Scaled l v u p x i t ∧ Impact l v (stack u) (temp false) s.mem t.mem := by
  obtain ⟨value,f⟩ := h.store b.toBound last (Nat.le_trans b.index_lt.le b.size)
    (b.digits.current b.index_lt) b.factor
  exact ⟨⟨⟨b.toBound.keep h.back.2 f,b.size,b.index_lt,
    (scalar b.room f (b := .factor) (by decide) rfl).trans b.factor,
    b.digits.keep b.room b.size f (by decide)⟩,value⟩,f⟩

theorem Minus.Ran.descend {j : Minus.Site c s} (h : Minus.Ran j xs log t)
    (b : Scaled l v u p x i s) (hi : 0 < i) :
    Partial l v p x (i-1) t.mem ∧
    residue t.mem (area l v .factor).base = encodeValue x ∧
    Bound l v u t i ∧ Impact l v (stack u) .short s.mem t.mem := by
  obtain ⟨value,f⟩ := h.store b.toBound hi (Nat.le_trans b.index_lt.le b.size)
    (b.digits.prior b.index_lt) b.result
  exact ⟨b.digits.descend hi b.index_lt b.size f value,
    (scalar b.room f.1 (b := .factor) (by decide) rfl).trans b.factor,
    b.toBound.keep h.back.2 f.1,f.1⟩

theorem Constant.Ran.finish {j : Constant.Site c s} (h : Constant.Ran j xs log t)
    (b : Scaled l v u p x 0 s) :
    Holds l v (product p x) t.mem ∧
    Bound l v u t 0 ∧ Impact l v (stack u) .short s.mem t.mem := by
  obtain ⟨value,f⟩ := h.store b.toBound b.result
  exact ⟨b.digits.finish b.index_lt b.size f value,b.toBound.keep h.back.2 f.1,f.1⟩

#print axioms Bound.keep
#print axioms Product.Ran.scale
#print axioms Minus.Ran.descend
#print axioms Constant.Ran.finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
