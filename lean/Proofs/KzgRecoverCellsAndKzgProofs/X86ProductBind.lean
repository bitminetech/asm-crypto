import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductRun
import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseBuffers

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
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

open Pointwise (Stage Buffers)
open Crypto.Kzg.BatchInverse (slot)
variable {p : Stage}

structure Bound (p : Stage) (l : Layout) (v : Input) (u s : Cpu) (i : Nat) : Prop where
  room : Table.Room l v (stack u)
  sp : s.regs.get .rsp = (stack u).body
  src : left p s = (slot (area l v p.left) i).base
  mul : right p s = (slot (area l v p.right) i).base
  dst : dest s = (area l v (temp false)).base

theorem Bound.same (h : Bound p l v u s i) (k : Bound p l v w t i)
    (st : (stack u).body = (stack w).body) : Same p s t :=
  ⟨h.sp.trans (st.trans k.sp.symm),h.src.trans k.src.symm,
    h.mul.trans k.mul.symm,h.dst.trans k.dst.symm⟩

theorem Bound.entry {b : Stage} (h : Bound p l v u s i) (r : Ready c b s) :
    Launch l v (stack u) (byteView s.mem) (byteView (launch c b s).mem) := by
  refine ⟨h.room,?_⟩
  intro q away
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,h.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away

theorem Site.pointers (j : Site p c s) (b : Bound p l v u s i) :
    j.call.cpu.regs.get .rdi = (slot (area l v p.left) i).base ∧
    j.call.cpu.regs.get .rsi = (slot (area l v p.right) i).base ∧
    j.call.cpu.regs.get .rdx = (area l v (temp false)).base ∧
    j.call.cpu.regs.get .rsp = (stack u).child := by
  rw [j.machine]
  obtain ⟨sp,a,d,e,_⟩ := j.ready.fields
  refine ⟨a.trans b.src,d.trans b.mul,e.trans b.dst,?_⟩
  rw [sp,b.sp]
  rfl

#print axioms Bound.same
#print axioms Bound.entry
#print axioms Site.pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
