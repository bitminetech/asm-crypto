import Proofs.KzgVerifyCellKzgProofBatch.X86ScalePowerArgs

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

structure Visit (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  cursor : Cursor c l v p y es u i s
  lt : i < v.commitments.size
  test : Test c s
  rights : Grants c .power (tested s)
  target : canonical (CellRoutine.target (call c.adx .pow) c.base) = true
  push : PermittedAccesses c.auth (args (tested s)) (Calls.call (call c.adx .pow))
    (Calls.callPush (args (tested s)))

variable (h : Visit c l v p y es u i s)
include h

attribute [local irreducible] args tested

theorem Visit.pointers :
    shiftAddr (tested s) = (Shifts.cell l v i).base := by
  obtain ⟨keep,mem,_,index⟩ := h.cursor.effect h.test
  have number : Rows.index s = BitVec.ofNat 64 i := by rw [← h.cursor.idx]; simp
  have shifts : (byteView s.mem).read64 ((stack u).body + 56#64) = (Columns.area l v 7).base :=
    h.cursor.bank.columns 7
  rw [shiftAddr,keep.1,h.cursor.bank.sp,mem,byteView_read64,shifts,index,number]
  exact Shifts.base l v i

theorem Visit.ready :
    let t := args (tested s)
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.rip = c.base + 1709#64 ∧
    t.regs.get .rdi = (Shifts.cell l v i).base ∧
    t.regs.get .rsi = (Scaling.exponent l v).base ∧
    t.regs.get .rdx = (Accumulator.temporary l v).base := by
  obtain ⟨keep,mem,pc,_⟩ := h.cursor.effect h.test
  rw [if_pos h.lt] at pc
  obtain ⟨after,written,next,dst,shift,work⟩ := args_effect (tested s) (keep.2.2.2.2.2.2.2.trans h.cursor.live)
  refine ⟨keep.trans after,written.trans mem,?_,dst.trans h.pointers,?_,?_⟩
  · rw [next,pc,BitVec.add_assoc];rfl
  · rw [shift,keep.2.2.2.2.2.2.1,h.cursor.bank.work,Scaling.address];rfl
  · rw [work,keep.2.2.2.2.2.2.1,h.cursor.bank.work,Scaling.temp_base];rfl

#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
