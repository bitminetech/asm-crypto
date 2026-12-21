import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateLaunch

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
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
  rights : Grants c .args (tested s)
  target : canonical (CellRoutine.target (call c.adx .interpolate) c.base) = true
  push : PermittedAccesses c.auth (args (tested s)) (Calls.call (call c.adx .interpolate))
    (Calls.callPush (args (tested s)))

variable (h : Visit c l v p y es u i s)
include h

attribute [local irreducible] args tested

theorem Visit.pointers :
    dest (tested s) = (CellRow.make l v i).poly.base ∧
    rightArg (tested s) = (Shifts.cell l v i).base := by
  obtain ⟨keep,mem,_,index⟩ := h.cursor.effect h.test
  have number : Rows.index s = BitVec.ofNat 64 i := by rw [← h.cursor.idx]; simp
  have cells : (byteView s.mem).read64 ((stack u).body + 32#64) = (Columns.area l v 4).base :=
    h.cursor.bank.columns 4
  have shifts : (byteView s.mem).read64 ((stack u).body + 56#64) = (Columns.area l v 7).base :=
    h.cursor.bank.columns 7
  rw [dest,rightArg,keep.1,h.cursor.bank.sp,mem,byteView_read64,byteView_read64,cells,shifts,index,number]
  constructor
  · rw [← CellRow.make_array l v i]
    exact CellRow.output_base _
  · exact Shifts.base l v i

theorem Visit.ready :
    let t := args (tested s)
    Arrays.Keep s t ∧ t.mem = s.mem.writeSize .q ((stack u).body + 192#64) (CellRow.make l v i).poly.base ∧
    t.rip = c.base + 1377#64 ∧
    t.regs.get .rdi = (CellRow.make l v i).poly.base ∧
    t.regs.get .rsi = (Shifts.cell l v i).base ∧
    t.regs.get .rdx = l.work + 8 + 266336#64 := by
  obtain ⟨keep,mem,pc,_⟩ := h.cursor.effect h.test
  rw [if_pos h.lt] at pc
  obtain ⟨after,written,next,dst,shift,work⟩ := args_effect (tested s) (keep.2.2.2.2.2.2.2.trans h.cursor.live)
  refine ⟨keep.trans after,?_,?_,dst.trans h.pointers.1,shift.trans h.pointers.2,?_⟩
  · rw [written,mem,keep.1,h.cursor.bank.sp,h.pointers.1]
  · rw [next,pc,BitVec.add_assoc];rfl
  · rw [work,keep.2.2.2.2.2.2.1,h.cursor.bank.work]

#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
