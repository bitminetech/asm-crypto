import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorWrite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u w : Cpu} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.X86_64 (byteView_read64)

theorem location (fit : (stack u).fits) (offset : Address) (lim : offset.toNat ≤ 24) :
    (⟨(stack u).body + offset,8⟩ : Region).Valid ∧
    Within (⟨(stack u).body + offset,8⟩ : Region) (stack u).localFrame := by
  let k := stack u
  have room : k.fits := fit
  have valid : k.localFrame.Valid :=
    stackRegion_valid _ _ (by unfold Stack.fits Stack.size at room; omega)
  have bound : offset.toNat + 8 ≤ k.localFrame.bytes := by change _ ≤ 88; omega
  have eq : regionSlice k.localFrame offset.toNat 8 = ⟨k.body + offset,8⟩ := by
    simp [Stack.body,Stack.localFrame,Crypto.HMACSHA256.stackRegion,regionSlice]
  have a := regionSlice_valid _ _ _ valid bound
  have b := regionSlice_inside _ _ _ valid bound
  rw [eq] at a b
  exact ⟨a,b⟩

theorem Bound.words {a : Arena.Area} (b : Bound l v u s i) (k : Keep s t)
    (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem))
    (off : Address) (lt : off.toNat ≤ 24) :
    t.mem.readSize .q (t.regs.get .rsp + off) = s.mem.readSize .q (s.regs.get .rsp + off) := by
  have loc := location b.room.space.room off lt
  rw [k.1,b.sp,byteView_read64,byteView_read64]
  exact Crypto.BlsPairingCheck.keep_word (a := (stack u).body + off)
    (fun q hit => f.locals b.room q (loc.2 q hit)) loc.1

theorem Bound.keep {a : Arena.Area} (b : Bound l v u s i) (k : Keep s t)
    (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) :
    Bound l v u t i := by
  have w := b.words k f 16#64 (by decide)
  obtain ⟨top,_,_,r,wk,_⟩ := k
  exact ⟨b.room,top.trans b.sp,wk.trans b.work,r.trans b.root,w.trans b.index⟩

open Short (Partial Holds scalar)
open Factor (coeff product)

structure Current (l : Layout) (v : Input) (u : Cpu) (p : Array Fr) (x : Fr)
    (i : Nat) (s : Cpu) : Prop extends Bound l v u s i where
  size : p.size ≤ 64
  index_lt : i < p.size
  factor : residue (byteView s.mem) (area l v .factor).base = encodeValue x
  digits : Partial l v p x i (byteView s.mem)

structure Scaled (l : Layout) (v : Input) (u : Cpu) (p : Array Fr) (x : Fr)
    (i : Nat) (s : Cpu) : Prop extends Current l v u p x i s where
  result : residue (byteView s.mem) (area l v (temp false)).base = encodeValue (coeff p i * x)

variable {p : Array Fr}

theorem Product.Ran.scale {zero : Bool} {j : Product.Site zero c s} (h : Product.Ran j xs log t)
    (b : Current l v u p x i s) (last : zero = true → i = 0) :
    Scaled l v u p x i t ∧ Impact l v (stack u) (temp false) (byteView s.mem) (byteView t.mem) := by
  obtain ⟨value,f⟩ := h.store b.toBound last (Nat.le_trans b.index_lt.le b.size)
    (b.digits.current b.index_lt) b.factor
  exact ⟨⟨⟨b.toBound.keep h.back.2 f,b.size,b.index_lt,
    (scalar b.room f (b := .factor) (by decide) rfl).trans b.factor,
    b.digits.keep b.room b.size f (by decide)⟩,value⟩,f⟩

theorem Minus.Ran.descend {j : Minus.Site c s} (h : Minus.Ran j xs log t)
    (b : Scaled l v u p x i s) (hi : 0 < i) :
    Partial l v p x (i-1) (byteView t.mem) ∧
    residue (byteView t.mem) (area l v .factor).base = encodeValue x ∧
    Bound l v u t i ∧ Impact l v (stack u) .short (byteView s.mem) (byteView t.mem) := by
  obtain ⟨value,f⟩ := h.store b.toBound hi (Nat.le_trans b.index_lt.le b.size)
    (b.digits.prior b.index_lt) b.result
  exact ⟨b.digits.descend hi b.index_lt b.size f value,
    (scalar b.room f.1 (b := .factor) (by decide) rfl).trans b.factor,
    b.toBound.keep h.back.2 f.1,f.1⟩

theorem Constant.Ran.finish {j : Constant.Site c s} (h : Constant.Ran j xs log t)
    (b : Scaled l v u p x 0 s) :
    Holds l v (product p x) (byteView t.mem) ∧
    Bound l v u t 0 ∧ Impact l v (stack u) .short (byteView s.mem) (byteView t.mem) := by
  obtain ⟨value,f⟩ := h.store b.toBound b.result
  exact ⟨b.digits.finish b.index_lt b.size f value,b.toBound.keep h.back.2 f.1,f.1⟩

#print axioms location
#print axioms Bound.words
#print axioms Bound.keep
#print axioms Product.Ran.scale
#print axioms Minus.Ran.descend
#print axioms Constant.Ran.finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
