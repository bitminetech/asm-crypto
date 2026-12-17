import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeldChild
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Active
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

namespace Iteration
variable {i : Fin (j.size q)} {x y z t : Point} {f : Record}

structure Sent (r : Runtime base b q fixed adx auth) (j : Iteration) (i : Fin (j.size q)) (tick : Nat)
    (x y : Point) (v : Cpu) : Prop where
  prep : ∃ z, Segment r tick x (j.beforeTrace base r.top b q i.val) z ∧
    Segment r (tick + (j.beforeTrace base r.top b q i.val).length) z
      (j.site.call.events base r.top) y
  held : HeldFrame r.start b x.cpu y.cpu
  incoming : Available r y
  launch : Launch r.start v y.cpu j.site.call base
  pending : Pending base b q j i.val v
  admitted : j.Admitted b q (stack r.start) fixed base adx auth y.cpu i

theorem AtTest.send (a : AtTest r j i.val x) (tick : Nat) :
    ∃ y v, Sent r j i tick x y v := by
  obtain ⟨z,first,act,held,p⟩ := a.prepare (i := i) tick
  obtain ⟨y,v,call,avail,same,launch⟩ :=
    act.dispatch (tick + (j.beforeTrace base r.top b q i.val).length) p.pc
  have before := same.pending p act.inside
  have images := r.image.installed r.entry.regions avail.carried before launch
  exact ⟨y,v,⟨z,first,call⟩,
    (held.trans (same.held r.entry)).trans
      (launch.held r.entry (call.platform.trans same.platform.symm)),avail,launch,before,
    before.admission (i := i) r.entry launch images r.rights
      (r.image.link _)⟩

theorem paired_stacks {left right : Region} (eq : left = right)
    (space : Allocation b q left fixed) (other : Allocation b q right fixed)
    (a : Crypto.X86_64.Environment (ownership b left fixed)) (d : Crypto.X86_64.Environment (ownership b right fixed))
    (ta tb : Nat) (level : s.regs.get .rsp = u.regs.get .rsp)
    (one : Launch s v x.cpu j.site.call base) (two : Launch u w z.cpu j.site.call base)
    (p : Pending base b q j i.val v) (q' : Pending base b q j i.val w)
    (h : j.Admitted b q left fixed base adx auth x.cpu i)
    (g : j.Admitted b q right fixed base adx auth z.cpu i)
    : ∃ f, ∃ y t : Point, Invoked base adx auth space a ta x.cpu j i f y.cpu ∧
      Invoked base adx auth other d tb z.cpu j i f t.cpu := by
  subst right
  obtain ⟨f,y,t,a,b⟩ := paired space a d ta tb level one two p q' h g
  exact ⟨f,⟨y⟩,⟨t⟩,a,b⟩

def Run (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point) (j : Iteration)
    (i : Fin (j.size q)) (f : Record) (y : Point) :=
  ∃ _a : Available r x, Invoked base adx auth r.entry.regions r.env tick x.cpu j i f y.cpu

theorem Sent.pair {ta tb : Nat} (a : Sent r j i ta x y v) (b' : Sent d j i tb z t w)
    (level : r.top = d.top) (ka kb : Nat) :
    ∃ f u w, Run r ka y j i f u ∧ Run d kb t j i f w := by
  have sp : r.start.regs.get .rsp = d.start.regs.get .rsp := by
    unfold Runtime.top at level
    bv_omega
  have area : stack r.start = stack d.start := by unfold stack;rw [sp]
  obtain ⟨f,u,o,one,two⟩ := paired_stacks (x := y) (z := t) (i := i) area r.entry.regions
    d.entry.regions r.env d.env ka kb sp a.launch b'.launch a.pending b'.pending
    a.admitted b'.admitted
  exact ⟨f,u,o,⟨a.incoming,one⟩,⟨b'.incoming,two⟩⟩

theorem Sent.arrive {ka : Nat} (a : Sent r j i tick x y v) (actual : Run r ka y j i f z) :
    Active r z ∧ Response base b q j i v z.cpu ∧ f.length ≤ limit adx ∧
      Allowed (ownership b (stack r.start) fixed) f := by
  obtain ⟨incoming,run⟩ := actual
  have response := run.response r.entry a.launch
  have kept := incoming.carried.trans run.carried
  have available : Available r z := ⟨kept,response.restored.live⟩
  refine ⟨⟨available,?_⟩,response,run.bounds⟩
  rw [response.restored.stack,← a.launch.sp,a.launch.frame.level]
  unfold Runtime.top;bv_omega

#print axioms AtTest.send
#print axioms Sent.pair
#print axioms Sent.arrive
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
