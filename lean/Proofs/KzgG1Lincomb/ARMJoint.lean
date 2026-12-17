import Proofs.KzgG1Lincomb.ARMEndFrame
import Proofs.KzgG1Lincomb.ARMBody

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


def literal (c : Context) : Region := ⟨c.base + 6752#64,144⟩

def Opening (c : Context) (s : State) :=
  c.Path c.entry (entryEvents c) s ∧ Initialized c s ∧
  Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view s)

structure Joint where
  ctx : Bool → Context
  same : Public (ctx false) (ctx true)
  ready : ∀ b, Ready (ctx b) (ctx b).entry
  inputs : ∀ b, (ctx b).req.Inputs (view (ctx b).entry)
  alive : ∀ b, Live (ctx b).entry
  link : ∀ b, Link (ctx b)
  ret : (ctx false).entry.readReg64 .lr = (ctx true).entry.readReg64 .lr

  snapshot : States
  opened : ∀ b, Opening (ctx b) (snapshot b)
  large : required (ctx false).req.n ≤ (ctx false).req.size
  access : ∀ b p, (literal (ctx b)).Contains p → (ctx b).entry.mem.canRead p 1 = true

namespace Joint
variable (j : Joint)

def session : Session where
  req := (j.ctx false).req
  frame := (j.ctx false).frame
  base := (j.ctx false).base
  entry := fun b => (j.ctx b).entry
  captured := j.snapshot
  layout := ⟨(j.ready false).layout,j.large⟩
  inputs := by
    intro b
    cases b
    · exact j.inputs false
    · rw [j.same.req];exact j.inputs true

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

theorem literal_eq : j.session.constant = literal (j.ctx b) := by
  unfold Session.constant literal
  rw [j.base_eq b]

theorem parent (h : (j.ctx b).Path s es t) : j.session.Parent b s es t := by
  rw [Session.Parent,j.base_eq b]
  exact h

theorem initial : j.session.Ready b (j.ctx b).entry := by
  have h := j.ready b
  constructor
  · rw [j.base_eq b]
    exact h.code

  · rw [j.req_eq b,j.frame_eq b]
    rw [j.literal_eq b]
    exact fun p hp => hp.elim (h.read p) (j.access b p)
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
    j.session.Parent b (j.ctx b).entry (entryEvents (j.ctx b)) (j.snapshot b) ∧
    Initialized (j.ctx b) (j.snapshot b) ∧
    j.session.Active b (j.snapshot b) := by
  obtain ⟨p,u,o⟩ := j.opened b
  have path := j.parent b p
  refine ⟨path,u,(j.initial b).keep path,⟨?_,Session.local_perm (b := b) (w := j.session) path⟩,fun _ _ => rfl⟩
  intro q hq _
  rw [j.frame_eq b] at hq
  exact o q hq

theorem enter : j.session.Here b (j.snapshot b) 76 := by
  obtain ⟨_,u,a⟩ := j.openFrame b
  refine ⟨⟨a,u.live,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [j.frame_eq b];exact u.stack
  · rw [j.req_eq b];exact u.result
  · rw [j.req_eq b];exact u.points
  · rw [j.req_eq b];exact u.count
  · rw [j.req_eq b];exact u.buf
  · rw [j.req_eq b];exact u.temp
  · have large : required (j.ctx b).req.n ≤ (j.ctx b).req.size := by
      rw [← j.req_eq b];exact j.large
    rw [u.pc,j.base_eq b,startOff,if_neg (Nat.not_lt.mpr large)]

theorem answer (h : j.session.Here b s 536) (status : s.readReg64 .x0 = 0#64)
    (out : j.session.req.Result (view (j.session.entry b)) (view s) 0#64) : Answer (j.ctx b) s := by
  have u := (j.openFrame b).2.1
  have ready := j.readyOf b h.active.ready
  refine ⟨ready,h.live,?_,?_,?_,?_,?_⟩
  · rw [← j.frame_eq b];exact h.stack
  · rw [← j.base_eq b];exact h.pc
  · intro p hp
    have eq := h.active.saved p (by rw [j.frame_eq b];exact hp)
    change _ = (view (j.snapshot b)).cells p at eq
    rw [u.memory] at eq
    exact eq
  · rw [j.req_eq b] at out
    rw [status];exact out
  · exact fun ne => False.elim (ne status)

theorem run (a : Session.Family j.session) (z : j.session.Shared)
    (permit : j.session.Permission) (svc : a.Callees) :
    ∃ T, a.Travel j.session.captured T a.bodyCost ∧ ∀ b, Answer (j.ctx b) (T b) := by
  obtain ⟨T,path,h⟩ := a.body (S := j.session.captured) z permit svc (j.enter)
    (fun b => by rw [j.req_eq b];exact (j.openFrame b).2.1.scalar)
  exact ⟨T,path,fun b => j.answer b (h b).1 (h b).2.1 (h b).2.2⟩

#print axioms run
#print axioms openFrame
#print axioms answer
end Joint

end Crypto.Kzg.G1Lincomb.ARM64
