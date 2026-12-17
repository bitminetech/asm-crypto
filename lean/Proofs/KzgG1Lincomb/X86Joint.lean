import Proofs.KzgG1Lincomb.X86EndFrame
import Proofs.KzgG1Lincomb.X86Body

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


def literal (c : Context) : Region := ⟨c.base + 1024#64,144⟩

def Opening (c : Context) (s : Cpu) :=
  c.Path c.entry (entryEvents c) s ∧ Initialized c s ∧
  Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view s)

structure Joint where
  ctx : Bool → Context
  same : Public (ctx false) (ctx true)
  ready : ∀ b, Ready (ctx b) (ctx b).entry
  inputs : ∀ b, (ctx b).req.Inputs (view (ctx b).entry)
  alive : ∀ b, Live (ctx b).entry
  link : ∀ b, Link (ctx b)

  snapshot : States
  opened : ∀ b, Opening (ctx b) (snapshot b)
  large : required (ctx false).req.n ≤ (ctx false).req.size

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
  adx := (j.ctx false).adx
  auth := fun b => (j.ctx b).auth

variable (b : Bool) {s t : Cpu} {es : Events}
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
theorem adx_eq : j.session.adx = (j.ctx b).adx := by
  cases b
  · rfl
  · exact j.same.adx

theorem literal_eq : j.session.constant = literal (j.ctx b) := by
  unfold Session.constant literal
  rw [j.base_eq b]

theorem parent (h : (j.ctx b).Path s es t) : j.session.Parent b s es t := by
  rw [Session.Parent,j.base_eq b,j.adx_eq b]
  exact h

theorem initial : j.session.Ready b (j.ctx b).entry := by
  have h := j.ready b
  constructor
  · rw [j.base_eq b,j.adx_eq b]
    exact h.code
  · rw [j.base_eq b,j.adx_eq b]
    exact h.rights

  · rw [j.req_eq b,j.frame_eq b]
    exact h.read
  · rw [j.req_eq b,j.frame_eq b]
    exact h.write

theorem readyOf (h : j.session.Ready b s) : Ready (j.ctx b) s := by
  refine ⟨(j.ready b).layout,?_,?_,?_,?_⟩
  · rw [← j.base_eq b,← j.adx_eq b]
    exact h.code
  · rw [← j.base_eq b,← j.adx_eq b]
    exact h.rights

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

theorem enter : j.session.Here b (j.snapshot b) 63 := by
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

theorem answer (h : j.session.Here b s 627) (status : s.regs.get .rax = 0#64)
    (out : j.session.req.Result (view (j.session.entry b)) (view s) 0#64) : Answer (j.ctx b) s := by
  have u := (j.openFrame b).2.1
  have ready := j.readyOf b h.active.ready
  refine ⟨ready,h.live,?_,?_,?_,?_,?_,?_⟩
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
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have frozen := (j.link b).frozen i.val i.isLt
    apply h.active.intact.outside
    · rw [j.frame_eq b]
      exact fun hit => frozen (ready.write _ (.inr hit)).2
    · rw [j.req_eq b]
      exact fun hit => frozen (ready.write _ (.inl hit)).2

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

end Crypto.Kzg.G1Lincomb.X86_64
