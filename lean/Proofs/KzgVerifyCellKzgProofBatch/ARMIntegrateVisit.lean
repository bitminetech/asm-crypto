import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateLaunch

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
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
    dest (tested s) = (CellRow.make l v i).poly.base ∧
    rightArg (tested s) = (Shifts.cell l v i).base := by
  obtain ⟨keep,mem,_,_,index⟩ := h.cursor.effect
  have number : s.readReg64 .x27 = BitVec.ofNat 64 i := by rw [← h.cursor.idx]; simp
  have cells : s.mem.read64 ((stack u).body + 32#64) = (Columns.area l v 4).base :=
    h.cursor.bank.columns 4
  have shifts : s.mem.read64 ((stack u).body + 56#64) = (Columns.area l v 7).base :=
    h.cursor.bank.columns 7
  rw [dest,rightArg,keep.1,h.cursor.bank.sp,mem,cells,shifts,index,number]
  constructor
  · rw [← CellRow.make_array l v i]
    exact CellRow.output_base _
  · exact Shifts.base l v i

theorem Visit.ready :
    let t := args (tested s)
    Arrays.Keep s t ∧ t.mem = s.mem.write64 ((stack u).body + 104#64) (CellRow.make l v i).poly.base ∧
    t.pc = c.base + 1160#64 ∧
    t.readReg64 .x0 = (CellRow.make l v i).poly.base ∧
    t.readReg64 .x1 = (Shifts.cell l v i).base ∧
    t.readReg64 .x2 = l.work + 8 + 266336#64 ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.area l v).base := by
  obtain ⟨keep,mem,pc,sum,index⟩ := h.cursor.effect
  rw [if_pos h.lt] at pc
  obtain ⟨after,written,next,dst,shift,work,pos,buf⟩ := args_effect (tested s) h.read
  refine ⟨keep.trans after,?_,?_,dst.trans h.pointers.1,shift.trans h.pointers.2,?_,?_,buf.trans (sum.trans h.cursor.sum)⟩
  · rw [written,mem,keep.1,h.cursor.bank.sp,h.pointers.1]
  · rw [next,pc,BitVec.add_assoc];rfl
  · rw [work,sum,h.cursor.sum,Accumulator.base,BitVec.add_assoc _ 262240#64];rfl
  · rw [pos,index,← h.cursor.idx]; simp

#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
