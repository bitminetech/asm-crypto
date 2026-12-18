import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

theorem Initial.capture (p : Initial base g msg dst a) : CaptureFacts a (captured a) := by

  have init := p.supply a (.start _)
  have align := eq_of_beq init.aligned
  have write := p.save
  rw [p.topEq] at align write
  exact capture_effect a p.aligned align write

theorem capture_pair (p : Initial base g msg dst a) (q : Initial base g msg dst b) :
    ∃ e, List.length e = 9 ∧ Path l base top a e (captured a) ∧ Path l base top b e (captured b) := by
  have same : a.sp = b.sp := by
    have h := p.topEq.symm.trans q.topEq
    unfold savedAt at h
    simpa only [BitVec.sub_add_cancel] using congrArg (· + BitVec.ofNat 64 96) h
  have x := p.ready (.start _) p.live
  have y := q.ready (.start _) q.live

  have left := Wrapper.capture_linked a p.pc p.live x.loaded p.aligned
    (by have e := eq_of_beq (p.supply a (.start _)).aligned; rw [p.topEq] at e;exact e)
    (by have h := p.save; rw [p.topEq] at h;exact h)
  have right := Wrapper.capture_linked b q.pc q.live y.loaded q.aligned
    (by have e := eq_of_beq (q.supply b (.start _)).aligned; rw [q.topEq] at e;exact e)
    (by have h := q.save; rw [q.topEq] at h;exact h)
  rw [same] at left
  exact ⟨_,rfl,.wrapper x left,.wrapper y right⟩

theorem Initial.header_path (p : Initial base g msg dst a) (h : CaptureFacts a s) :
    Path l base top s (headerEvents s) (headerState s) := by
  have pc : s.pc = base + 36#64 := by rw [h.pc,p.pc]
  have f := saved_frame p.inputs.room h
  have ready := p.ready f (h.live.trans p.live)
  apply Path.wrapper ready

  exact Wrapper.header_linked s pc ready.live ready.loaded (p.header h)

theorem Initial.atTop (p : Initial base g msg dst a) (h : CaptureFacts a s) : s.sp = top :=
  h.stack.trans p.topEq.symm

theorem Initial.here (p : Initial base g msg dst a) (h : CaptureFacts a s) : s.pc = base + 36#64 :=
  h.pc.trans (congrArg (· + _) p.pc)

theorem header_pair (p : Initial base g msg dst a) (q : Initial base g msg dst b) (x : CaptureFacts a s) (y : CaptureFacts b t) :
    ∃ e, List.length e = 10 ∧ Path l base top s e (headerState s) ∧ Path l base top t e (headerState t) := by
  have left := p.header_path x
  have right := q.header_path y
  have pc := (p.here x).trans (q.here y).symm
  have work := (x.work.trans p.inputs.work).trans (y.work.trans q.inputs.work).symm
  have ma := (x.msg.trans p.inputs.message).trans (y.msg.trans q.inputs.message).symm
  have mb := (x.dst.trans p.inputs.domain).trans (y.dst.trans q.inputs.domain).symm
  have stack := (p.atTop x).trans (q.atTop y).symm
  have same : headerEvents s = headerEvents t := by
    simp only [headerEvents,pc,work,ma,mb,stack]
  refine ⟨_,rfl,left,?_⟩
  rw [same]
  exact right

#print axioms Initial.capture
#print axioms capture_pair
#print axioms Initial.header_path
#print axioms Initial.atTop
#print axioms Initial.here
#print axioms header_pair

end Crypto.BlsHashToG2Point.ARM64.Stages
