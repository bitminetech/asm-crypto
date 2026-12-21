import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorRun
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCall

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

variable {l : Layout} {v : Input} {c : Context} {s t u w : CPU} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

structure Bound (l : Layout) (v : Input) (u s : CPU) (i : Nat) : Prop where
  room : Table.Room l v (stack u)
  sp : s.reg 2 = (stack u).body
  work : s.reg 20 = l.work + 8#64
  root : s.reg 19 = 1582080#64
  index : s.reg 25 = BitVec.ofNat 64 i
  ptr : s.reg 24 = (area l v .short).base

theorem Bound.same (h : Bound l v u s i) (k : Bound l v w t i)
    (st : (stack u).body = (stack w).body) : Same s t :=
  ⟨h.sp.trans (st.trans k.sp.symm),h.work.trans k.work.symm,
    h.ptr.trans k.ptr.symm,h.index.trans k.index.symm,h.root.trans k.root.symm⟩

theorem Bound.entry {b : Step} (h : Bound l v u s i) (r : Ready c b s) :
    Launch l v (stack u) s.mem (launch c b s).mem := by
  refine ⟨h.room,?_⟩
  intro q away
  exact congrFun r.stable q

theorem Bound.digit (h : Bound l v u s i) :
    s.reg 24 + (s.reg 25 <<< 5) = (Short.digit l v i).base := by
  rw [← Short.address,h.index,h.ptr]

theorem Bound.factor (h : Bound l v u s i) :
    s.reg 20 + 1582080#64 = (area l v .factor).base := by
  rw [h.work,Arena.base];rfl

theorem Bound.tmp (h : Bound l v u s i) :
    s.reg 20 + 1582144#64 = (area l v (temp true)).base := by
  rw [h.work,Short.temp_base];rfl

theorem Bound.first (h : Bound l v u s i) :
    s.reg 24 = (Short.digit l v 0).base := by
  rw [← Short.first,h.ptr]

#print axioms Bound.same
#print axioms Bound.entry
#print axioms Bound.digit
#print axioms Bound.factor
#print axioms Bound.tmp
#print axioms Bound.first
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
