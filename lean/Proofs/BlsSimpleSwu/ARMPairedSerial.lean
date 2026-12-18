import Proofs.BlsSimpleSwu.ARMOrient
import Proofs.BlsSimpleSwu.ARMExit

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def pointValue (origin out : State) : Point := readPoint out.mem (output origin).base

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = status (parameter c.cpu)
  returned : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  resultPoint : ∀ p, reference (parameter c.cpu) = some p → pointValue c.cpu out = p
  rejected : reference (parameter c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

variable {base : Address} {s t : State}

theorem serial_failure (c : Invocation base) (h : Rejected base c.cpu s) (post : Returned 10 c.cpu s) :
    SerialResult c (returned 10 s) := by
  have none : reference (parameter c.cpu) = none := (plan_reference _ c.canonical).symm.trans h.value
  refine ⟨?_,post.pc,post.stack,post.saved,post.live,?_,?_,?_⟩
  · rw [status,none]; exact post.value
  · intro p yes; rw [none] at yes; contradiction
  · intro _ p held
    rw [post.memory]; exact h.frame p (fun hit => c.stackOutput p ⟨hit,held⟩)
  · intro p away _
    rw [post.memory]; exact h.frame p away

theorem serial_success (c : Invocation base) (h : Oriented base c.cpu s) (post : Returned 0 c.cpu s) :
    SerialResult c (returned 0 s) := by
  refine ⟨?_,post.pc,post.stack,post.saved,post.live,?_,?_,?_⟩
  · rw [status,h.value]; exact post.value
  · intro p yes
    rw [pointValue,post.memory]
    exact Option.some.inj (h.value.symm.trans yes)
  · intro none; rw [h.value] at none; contradiction
  · intro p away off
    rw [post.memory]; exact h.frame p away off

def pairedBound := selectionBound + orientationBound + 9

theorem paired_serial (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ev, ev.length ≤ pairedBound ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      SerialResult a sa ∧ SerialResult b sb := by
  obtain ⟨_,_,_,n,pa,pb,selected⟩ := paired_selection a b same
  rcases selected with ⟨x,y,ha,hb⟩ | ⟨fa,fb⟩
  · obtain ⟨_,_,_,m,qa,qb,ua,ub⟩ := through_orientation a b same ha hb
    obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same .success ua.cursor ub.cursor ua.context ub.context ua.saved ub.saved
    refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,
      serial_success a ua va,serial_success b ub vb⟩
    rw [List.length_append,List.length_append,k]
    exact Nat.add_le_add_right (Nat.add_le_add n m) 9
  · obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same .failure fa.cursor fb.cursor fa.context fb.context fa.saved fb.saved
    refine ⟨_,_,_,?_,pa.append ra,pb.append rb,serial_failure a fa va,serial_failure b fb vb⟩
    rw [List.length_append,k]
    exact Nat.add_le_add_right (n.trans (Nat.le_add_right _ orientationBound)) 9

#print axioms serial_failure
#print axioms serial_success
#print axioms paired_serial

end Crypto.BlsSimpleSwu.ARM64
