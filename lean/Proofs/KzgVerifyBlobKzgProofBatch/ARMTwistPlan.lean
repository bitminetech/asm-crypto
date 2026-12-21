import Proofs.KzgVerifyBlobKzgProofBatch.ARMPadFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Transport (origin)
open Crypto.Kzg.VerifyImpl (Twist)

structure AccessPlan (ctx : Context) (r : Region) (s : State) : Prop where
  xy : Transport.Access ctx .twist s
  one : ∀ h : Transport.Site ctx .twist s, Transport.Access ctx .real h.out
  fixed : ∀ h : Transport.Site ctx .twist s,
    Twist s.mem (origin ctx.base s .twist) (origin ctx.base h.out .real)
  valid : ∀ h : Transport.Site ctx .twist s, (⟨origin ctx.base h.out .real,48⟩ : Region).Valid
  apart : ∀ h : Transport.Site ctx .twist s,
    (slot r 525512 288).Disjoint ⟨origin ctx.base h.out .real,48⟩
  pad : ∀ h : Transport.Site ctx .twist s, ∀ k : Transport.Site ctx .real h.out,
    PacketPad.Grants ctx k.out

def AccessPlan.setup (g : AccessPlan ctx (l.scratch v) s)
    (d : Tail.Packet l v caller s) (pos : s.pc = PointAdd.link ctx true) (live : s.status = .Running) :
    Setup ctx (l.scratch v) s := by
  let h := g.xy.site pos live
  let k := (g.one h).site h.result.1 h.live
  have m := d.keep h.held h.result.2.1
  have n := m.keep k.held k.result.2.1
  exact ⟨h,d.packet,h.out,rfl,k,m.packet,g.fixed h,g.valid h,g.apart h,k.out,rfl,
    (g.pad h k).start n k.result.1 k.live⟩

theorem Setup.effect (h : Setup ctx (l.scratch v) s)
    (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) s.mem h.last.mem := by
  have room := valid.ready.space
  have first : Caller.Effect l v (frame caller) s.mem h.middle.mem := by
    rw [h.first.2,addr _ 584 192,show 524928 + 584 = (525512 : Nat) from rfl]
    have ok := valid.ready.usable 525512 192 (by decide) (by omega)
    apply space.slot (Nat.zero_le _) ok
    intro q _ _ miss
    exact BlsFp12Conjugate.copied_outside s.mem (slot (l.scratch v) 525512 192).base
      (origin ctx.base s .twist) 24 ok.valid q miss
  apply first.trans
  rw [h.second.2,BitVec.add_assoc,show 584#64 + 192#64 = 776#64 from rfl,
    addr _ 776 48,show 524928 + 776 = (525704 : Nat) from rfl]
  have ok := valid.ready.usable 525704 48 (by decide) (by omega)
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  exact BlsFp12Conjugate.copied_outside h.middle.mem (slot (l.scratch v) 525704 48).base
    (origin ctx.base h.middle .real) 6 ok.valid q miss

theorem Setup.frameState (h : Setup ctx (l.scratch v) s)
    (finish : PacketBuild.FinishedAt h t)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) s.mem t.mem ∧
    t.pc = ctx.base + 1408#64 ∧ t.status = .Running := by
  cases finish
  have m : Tail.Packet l v caller h.middle := by
    rw [h.moved]
    exact d.keep h.xy.held h.xy.result.2.1
  have n : Tail.Packet l v caller h.last := by
    rw [h.copied]
    exact m.keep h.one.held h.one.result.2.1
  obtain ⟨last,eff,live⟩ := h.zero.frameState n valid space
  exact ⟨last,(h.effect valid space).trans eff,h.zero.state.1,live⟩

#print axioms AccessPlan.setup
#print axioms Setup.effect
#print axioms Setup.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist
