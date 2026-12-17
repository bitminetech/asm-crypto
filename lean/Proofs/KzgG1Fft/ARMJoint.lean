import Proofs.KzgG1Fft.ARMFinish
import Proofs.KzgG1Fft.ARMExecution

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


structure Joint where
  ctx : Bool → Context
  same : Public (ctx false) (ctx true)
  ready : ∀ b, Ready (ctx b) (ctx b).entry
  inputs : ∀ b, (ctx b).req.Inputs (view (ctx b).entry)
  alive : ∀ b, Live (ctx b).entry
  link : ∀ b, Link (ctx b)
  ret : (ctx false).entry.readReg64 .lr = (ctx true).entry.readReg64 .lr

namespace Joint
variable (j : Joint)

def session : Session where
  req := (j.ctx false).req
  frame := (j.ctx false).frame
  base := (j.ctx false).base
  entry := fun b => (j.ctx b).entry
  captured := fun b => captured (j.ctx b)
  layout := (j.ready false).layout
  inputs := by
    intro b
    cases b
    · exact j.inputs false
    · rw [j.same.req];exact j.inputs true
  space := rfl

variable (b : Bool) {s t : State} {es : Events}
theorem req_eq : j.session.req = (j.ctx b).req := by
  cases b
  · rfl
  · exact j.same.req
theorem frame_eq : j.session.frame = (j.ctx b).frame := by
  cases b
  · rfl
  · exact j.same.stack
theorem base_eq : j.session.base = (j.ctx b).base := by
  cases b
  · rfl
  · exact j.same.base

theorem parent (h : (j.ctx b).Path s es t) : j.session.Parent b s es t := by
  rw [Session.Parent,j.base_eq b]
  exact h

theorem initial : j.session.Ready b (j.ctx b).entry := by
  have h := j.ready b
  constructor
  · rw [j.base_eq b]
    exact h.code

  · rw [j.req_eq b,j.frame_eq b]
    exact h.read
  · rw [j.req_eq b,j.frame_eq b]
    exact h.write

theorem readyOf (h : j.session.Ready b s) : Ready (j.ctx b) s := by
  refine ⟨(j.ready b).layout,?_,?_,?_⟩
  · rw [← j.base_eq b]
    exact h.code

  · rw [← j.req_eq b,← j.frame_eq b]
    exact h.read
  · rw [← j.req_eq b,← j.frame_eq b]
    exact h.write

theorem openFrame :
    j.session.Parent b (j.ctx b).entry (entryEvents (j.ctx b)) (captured (j.ctx b)) ∧
    Initialized (j.ctx b) (captured (j.ctx b)) ∧
    j.session.Active b (captured (j.ctx b)) := by
  obtain ⟨p,u,o⟩ := (j.ready b).reserve (j.alive b)
  have path := j.parent b p
  refine ⟨path,u,(j.initial b).keep path,⟨?_,Session.local_perm (b := b) (w := j.session) path⟩,fun _ _ => rfl⟩
  intro q hq _
  rw [j.frame_eq b] at hq
  exact o q hq

theorem answer (h : j.session.At b s (.phase .done))
    (out : j.session.req.Result (view (j.session.entry b)) (view s)) : Answer (j.ctx b) s := by
  have u := (j.openFrame b).2.1
  have ready := j.readyOf b h.active.ready
  refine ⟨ready,?_,?_,?_,?_⟩
  · rw [← j.req_eq b,← j.frame_eq b]
    exact h.mark.regs
  · rw [← j.base_eq b]
    exact h.mark.pc
  · intro p hp
    have eq := h.active.saved p (by rw [j.frame_eq b];exact hp)
    change _ = (view (captured (j.ctx b))).cells p at eq
    rw [u.memory] at eq
    exact eq
  · rw [j.req_eq b] at out
    exact out

#print axioms openFrame
#print axioms answer
end Joint

end Crypto.Kzg.G1Fft.ARM64
