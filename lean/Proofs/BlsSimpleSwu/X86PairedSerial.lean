import Proofs.BlsSimpleSwu.X86Exit

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def pointValue (origin out : Cpu) := readPoint out.mem (output origin).base

structure SerialResult (origin out : Cpu) : Prop where
  status : out.regs.get .rax = status (parameter origin)
  returned : out.rip = origin.mem.readSize .q (origin.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = origin.regs.get .rsp + 8#64
  saved : ∀ i, out.regs.get (Crypto.X86_64.savedReg i) = origin.regs.get (Crypto.X86_64.savedReg i)
  resultPoint : ∀ p, reference (parameter origin) = some p → pointValue origin out = p
  rejected : reference (parameter origin) = none →
    ∀ p, (output origin).Contains p → out.mem.read p = origin.mem.read p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → out.mem.read p = origin.mem.read p


theorem serial_failure (c : Finishing fast base) (h : Rejected base c.cpu s) (post : Returned false c.cpu s) :
    SerialResult c.cpu (returned false s) := by
  have none : reference (parameter c.cpu) = none := (plan_reference _ c.canonical).symm.trans h.value
  refine ⟨?_,post.pc,post.live,post.stack,post.saved,?_,?_,?_⟩
  · rw [status,none]; exact post.value
  · intro p yes; rw [none] at yes; contradiction
  · intro _ p held
    rw [post.memory]; exact h.frame p (fun hit => c.gate.geometry.outsideOutput p ⟨hit,held⟩)
  · intro p away _
    rw [post.memory]; exact h.frame p away

theorem serial_success (c : Finishing fast base) (h : Oriented base c.cpu s) (post : Returned true c.cpu s) :
    SerialResult c.cpu (returned true s) := by
  refine ⟨?_,post.pc,post.live,post.stack,post.saved,?_,?_,?_⟩
  · rw [status,h.value]; exact post.value
  · intro p yes
    rw [pointValue,post.memory]
    exact Option.some.inj (h.value.symm.trans yes)
  · intro none; rw [h.value] at none; contradiction
  · intro p away off
    rw [post.memory]; exact h.frame p away off

def pairedBound (fast : Bool) := selectionBound fast + orientationBound fast + 9

theorem paired_serial (a b : Finishing fast base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ pairedBound fast ∧
      Path fast base a.authority a.cpu ev sa ∧ Path fast base b.authority b.cpu ev sb ∧
      SerialResult a.cpu sa ∧ SerialResult b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,selected⟩ := paired_selection a.toTrialCall b.toTrialCall same
  rcases selected with ⟨x,y,ha,hb⟩ | ⟨fa,fb⟩
  · obtain ⟨_,_,_,m,qa,qb,ua,ub⟩ := through_orientation a b same ha hb
    obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same true ua.toOutputState ub.toOutputState
    refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,
      serial_success a ua va,serial_success b ub vb⟩
    rw [List.length_append,List.length_append,k]
    exact Nat.add_le_add_right (Nat.add_le_add n m) 9
  · obtain ⟨_,k,ra,rb,va,vb⟩ := exit_pair a b same false (s := _) (t := _)
      ⟨fa.cursor,fa.saved,fun p h _ => fa.frame p h⟩ ⟨fb.cursor,fb.saved,fun p h _ => fb.frame p h⟩
    refine ⟨_,_,_,?_,pa.append ra,pb.append rb,serial_failure a fa va,serial_failure b fb vb⟩
    rw [List.length_append,k]
    exact Nat.add_le_add_right (n.trans (Nat.le_add_right _ (orientationBound fast))) 9

#print axioms serial_failure
#print axioms serial_success
#print axioms paired_serial

end Crypto.BlsSimpleSwu.X86_64
