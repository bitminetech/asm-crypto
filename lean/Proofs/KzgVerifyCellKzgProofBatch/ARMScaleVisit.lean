import Proofs.KzgVerifyCellKzgProofBatch.ARMScalePowerArgs

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

structure Visit (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i : Nat) (s : State) : Prop where
  cursor : Cursor c l v p y es u i s
  lt : i < v.commitments.size
  read : Read (tested s)

variable (h : Visit c l v p y es u i s)
include h

attribute [local irreducible] args tested

theorem Visit.pointers :
    shiftAddr (tested s) = (Shifts.cell l v i).base := by
  obtain ⟨keep,mem,_,_,index⟩ := h.cursor.effect
  have number : s.readReg64 .x27 = BitVec.ofNat 64 i := by rw [← h.cursor.idx]; simp
  have shifts : s.mem.read64 ((stack u).body + 56#64) = (Columns.area l v 7).base :=
    h.cursor.bank.columns 7
  rw [shiftAddr,keep.1,h.cursor.bank.sp,mem,shifts,index,number]
  exact Shifts.base l v i

theorem Visit.ready :
    let t := args (tested s)
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = c.base + 1376#64 ∧
    t.readReg64 .x0 = (Shifts.cell l v i).base ∧
    t.readReg64 .x1 = (Scaling.exponent l v).base ∧
    t.readReg64 .x2 = (Accumulator.temporary l v).base ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.temporary l v).base := by
  obtain ⟨keep,mem,pc,sum,index⟩ := h.cursor.effect
  rw [if_pos h.lt] at pc
  obtain ⟨after,written,next,dst,shift,work,pos,buf⟩ := args_effect (tested s) h.read
  refine ⟨keep.trans after,written.trans mem,?_,dst.trans h.pointers,?_,work.trans (sum.trans h.cursor.sum),?_,buf.trans (sum.trans h.cursor.sum)⟩
  · rw [next,pc,BitVec.add_assoc];rfl
  · rw [shift,sum,h.cursor.sum,Scaling.exponent_base]
  · rw [pos,index,← h.cursor.idx]; simp

#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
