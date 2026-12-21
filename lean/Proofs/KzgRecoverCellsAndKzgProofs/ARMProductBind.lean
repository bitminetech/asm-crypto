import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductRun
import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseBuffers

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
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

open Pointwise (Stage Buffers)
open Crypto.Kzg.BatchInverse (slot)
variable {p : Stage}

structure Bound (p : Stage) (l : Layout) (v : Input) (u s : State) (i : Nat) : Prop where
  room : Table.Room l v (stack u)
  sp : s.sp = (stack u).body
  src : left p s = (slot (area l v p.left) i).base
  mul : right p s = (slot (area l v p.right) i).base
  dst : dest s = (area l v (temp false)).base

theorem Bound.same (h : Bound p l v u s i) (k : Bound p l v w t i)
    (st : (stack u).body = (stack w).body) : Same p s t :=
  ⟨h.sp.trans (st.trans k.sp.symm),h.src.trans k.src.symm,
    h.mul.trans k.mul.symm,h.dst.trans k.dst.symm⟩

theorem Bound.entry {b : Stage} (h : Bound p l v u s i) (r : Ready c b s) :
    Launch l v (stack u) s.mem (launch c b s).mem := by
  refine ⟨h.room,?_⟩
  intro q away
  exact congrFun r.stable q

theorem Site.pointers (j : Site p c s) (b : Bound p l v u s i) :
    j.call.cpu.readReg64 .x0 = (slot (area l v p.left) i).base ∧
    j.call.cpu.readReg64 .x1 = (slot (area l v p.right) i).base ∧
    j.call.cpu.readReg64 .x2 = (area l v (temp false)).base ∧
    j.call.cpu.sp = (stack u).child := by
  rw [j.machine]
  obtain ⟨sp,a,d,e,_⟩ := j.ready.fields
  refine ⟨a.trans b.src,d.trans b.mul,e.trans b.dst,?_⟩
  rw [sp,b.sp]
  exact (BitVec.sub_zero _).symm

#print axioms Bound.same
#print axioms Bound.entry
#print axioms Site.pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
