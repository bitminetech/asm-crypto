import Proofs.BlsCoreVerifyPoint.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}


def launch (a : State) := entered .parse (cleared a)

theorem Entry.zero_path (p : Entry l msg dst base a) :
    LinkedExecution (imageAt base) (start a) (Wrapper.writeEvents false (base + 52#64) (stack a).body l.valid) (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  have dest : writeDest false (start a) = l.valid := active.output
  have grant : (start a).mem.canWrite (writeDest false (start a)) 8 = true := by
    rw [dest]
    exact (retained_write_all p.effect.access l.valid 8).trans p.output
  have run := Wrapper.write_linked (base := base) false (start a) pos active.live (p.image _ p.effect) grant
  rw [dest,pos,active.stack] at run
  exact run

theorem Entry.launched (p : Entry l msg dst base a) :
    Landing l msg (stack a) base .parse (launch a) ∧
      Trail l (stack a) (memory (start a)) (memory (launch a)) ∧
      (memory (launch a)).read64 l.valid = 0 := by
  have h := p.clear
  refine ⟨h.active.invoke .parse h.pc,?_⟩
  unfold launch
  rw [invocation_memory base .parse (cleared a) h.pc]
  exact ⟨h.trail,h.zero⟩

theorem Entry.begin_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (same : a.sp = b.sp) :
    ∃ events : List InstructionObservation, events.length ≤ 20 ∧
      LinkedExecution (imageAt base) a events (launch a) ∧ LinkedExecution (imageAt base) b events (launch b) := by
  have c := p.clear
  have d := q.clear
  have first := p.zero_path
  have second := q.zero_path
  have eq : stack a = stack b := by unfold stack;rw [same]
  rw [eq] at first
  have lft := Wrapper.capture_linked a p.regs.pc p.regs.live (p.image a (.refl _ _ _)) p.aligned p.frame p.save
  have rgt := Wrapper.capture_linked b q.regs.pc q.regs.live (q.image b (.refl _ _ _)) q.aligned q.frame q.save
  rw [same] at lft
  obtain ⟨e,n,x,y⟩ := invoke_paired .parse c.pc d.pc c.active.live d.active.live
    (by rw [c.active.stack,d.active.stack,eq]) (p.image _ p.after_clear) (q.image _ q.after_clear)
  have len : (Wrapper.captureEvents base b.sp).length = 13 := rfl
  have count : (Wrapper.writeEvents false (base + 52#64) (stack b).body l.valid).length = 1 := rfl
  exact ⟨_,by rw [List.length_append,len,List.length_append,count];omega,
    lft.append (first.append x),rgt.append (second.append y)⟩

#print axioms Entry.zero_path
#print axioms Entry.launched
#print axioms Entry.begin_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
