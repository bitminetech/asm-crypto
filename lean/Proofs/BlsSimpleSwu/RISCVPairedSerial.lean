import Proofs.BlsSimpleSwu.RISCVOrient
import Proofs.BlsSimpleSwu.RISCVSerialABI

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.HMACSHA256.RISCV64 (frameSlot aligned_link)
open Crypto.BlsG2Uncompress.RISCV64 (Fixed)

variable {base : Addr} {s t : CPU}

structure Returned (ok : Bool) (origin start : CPU) : Prop where
  value : (returned ok start).reg 10#5 = if ok then 0#64 else 10#64
  pc : (returned ok start).pc = origin.reg 1#5
  stack : (returned ok start).reg 2#5 = origin.reg 2#5
  saved : ∀ i : Fin 13, (returned ok start).reg (frameSlot i.val).register = origin.reg (frameSlot i.val).register
  memory : (returned ok start).mem = start.mem

theorem exit_result (c : Invocation base) (ok : Bool) (cur : Cursor base c.cpu s (returnOffset ok))
    (held : ∀ p, (saveArea c.cpu).Contains p → s.mem.cells p = (execute capture c.cpu).mem.cells p) :
    Returned ok c.cpu s := by
  obtain ⟨status,sp,mem⟩ := returned_effect ok s
  have abi := serial_abi_of_slots c (restored_slots ok s cur.stack)
    (fun p h => (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (held p h))
  refine ⟨status,abi.address.trans (aligned_link _ c.alignedReturn),?_,abi.saved,mem⟩
  rw [sp,cur.stack]
  change c.cpu.reg 2#5 - 992#64 + 992#64 = _
  bv_omega

theorem exit_pair (a b : Invocation base) (same : SamePublic a.cpu b.cpu) (ok : Bool)
    (ca : Cursor base a.cpu s (returnOffset ok)) (cb : Cursor base b.cpu t (returnOffset ok))
    (ha : Context a.cpu s) (hb : Context b.cpu t)
    (sa : ∀ p, (saveArea a.cpu).Contains p → s.mem.cells p = (execute capture a.cpu).mem.cells p)
    (sb : ∀ p, (saveArea b.cpu).Contains p → t.mem.cells p = (execute capture b.cpu).mem.cells p) :
    ∃ events, events.length = 16 ∧ Path a.cpu s events (returned ok s) ∧
      Path b.cpu t events (returned ok t) ∧ Returned ok a.cpu s ∧ Returned ok b.cpu t := by
  have stack := ca.stack.trans ((congrArg (· - 992#64) same.stack).trans cb.stack.symm)
  obtain ⟨ev,n,pa,pb⟩ := finish_paired ok s t ca.pc cb.pc stack
    (ha.wrapper (c := a)) (hb.wrapper (c := b)) (ha.executable (c := a)) (hb.executable (c := b))
    (restore_reads (c := a) ha ca.stack) (restore_reads (c := b) hb cb.stack)
  exact ⟨ev,n,wrapper_path a pa ha,wrapper_path b pb hb,exit_result a ok ca sa,exit_result b ok cb sb⟩

def pointValue (origin out : CPU) := readPoint out.mem (output origin).base

structure SerialResult (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = status (parameter c.cpu)
  returned : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  resultPoint : ∀ p, reference (parameter c.cpu) = some p → pointValue c.cpu out = p
  rejected : reference (parameter c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p


theorem serial_failure (c : Invocation base) (h : Rejected base c.cpu s) (post : Returned false c.cpu s) :
    SerialResult c (returned false s) := by
  have none : reference (parameter c.cpu) = none := (plan_reference _ c.canonical).symm.trans h.value
  refine ⟨?_,post.pc,post.stack,post.saved,?_,?_,?_⟩
  · rw [status,none]; exact post.value
  · intro p yes; rw [none] at yes; contradiction
  · intro _ p held
    rw [post.memory]; exact h.frame p (fun hit => c.stackOutput p ⟨hit,held⟩)
  · intro p away _
    rw [post.memory]; exact h.frame p away

theorem serial_success (c : Invocation base) (h : Oriented base c.cpu s) (post : Returned true c.cpu s) :
    SerialResult c (returned true s) := by
  refine ⟨?_,post.pc,post.stack,post.saved,?_,?_,?_⟩
  · rw [status,h.value]; exact post.value
  · intro p yes
    rw [pointValue,post.memory]
    exact Option.some.inj (h.value.symm.trans yes)
  · intro none; rw [h.value] at none; contradiction
  · intro p away off
    rw [post.memory]; exact h.frame p away off

def pairedBound := selectionBound + orientationBound + 16

theorem paired_serial (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ pairedBound ∧
      Path a.cpu a.cpu ev sa ∧ Path b.cpu b.cpu ev sb ∧
      SerialResult a sa ∧ SerialResult b sb := by
  obtain ⟨_,_,_,n,pa,pb,selected⟩ := paired_selection a b same
  rcases selected with ⟨x,y,ha,hb⟩ | ⟨fa,fb⟩
  · obtain ⟨_,_,_,m,qa,qb,ua,ub⟩ := through_orientation a b same ha hb
    obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same true ua.cursor ub.cursor ua.context ub.context ua.saved ub.saved
    refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,
      serial_success a ua va,serial_success b ub vb⟩
    rw [List.length_append,List.length_append,k]
    exact Nat.add_le_add_right (Nat.add_le_add n m) 16
  · obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same false fa.cursor fb.cursor fa.context fb.context fa.saved fb.saved
    refine ⟨_,_,_,?_,pa.append ra,pb.append rb,serial_failure a fa va,serial_failure b fb vb⟩
    rw [List.length_append,k]
    exact Nat.add_le_add_right (n.trans (Nat.le_add_right _ orientationBound)) 16

#print axioms exit_result
#print axioms exit_pair
#print axioms serial_failure
#print axioms serial_success
#print axioms paired_serial

end Crypto.BlsSimpleSwu.RISCV64
