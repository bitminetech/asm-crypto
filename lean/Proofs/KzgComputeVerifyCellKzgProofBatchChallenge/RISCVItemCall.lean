import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHeldChild
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVActive
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

namespace Iteration
variable {i : Fin (j.size q)} {x y z t : Point} {f : Record}

structure Sent (r : Runtime base b q fixed) (j : Iteration) (i : Fin (j.size q)) (tick : Nat)
    (x y : Point) (v : CPU) : Prop where
  prep : ∃ z, Segment r tick x (j.beforeTrace base r.top b q i.val) z ∧
    Segment r (tick + (j.beforeTrace base r.top b q i.val).length) z
      (j.site.call.events base r.top) y
  held : HeldFrame r.start b x.cpu y.cpu
  incoming : Available r y
  launch : Launch r.start v y.cpu j.site.call base
  pending : Pending base b q j i.val v
  admitted : j.Admitted b q (stack r.start) fixed base y.cpu i

theorem AtTest.send (a : AtTest r j i.val x) (tick : Nat) :
    ∃ y v, Sent r j i tick x y v := by
  obtain ⟨z,first,act,held,p⟩ := a.prepare (i := i) tick
  obtain ⟨y,v,call,avail,same,launch⟩ :=
    act.dispatch (tick + (j.beforeTrace base r.top b q i.val).length) p.pc
  have before := same.pending p
  have images := r.image.installed r.entry.regions avail.carried before launch
  exact ⟨y,v,⟨z,first,call⟩,
    (held.trans (same.held r.entry)).trans
      (launch.held r.entry),avail,launch,before,
    before.admission (i := i) r.entry launch images (avail.rights r.initial)
      (r.image.link _)⟩

theorem paired_stacks {left right : Region} (eq : left = right)
    (space : Allocation b q left fixed) (other : Allocation b q right fixed)
    (a : Crypto.RISCV64.MemorySchedule (ownership b left fixed).protected) (d : Crypto.RISCV64.MemorySchedule (ownership b right fixed).protected)
    (ta tb : Nat) (level : s.reg 2#5 = u.reg 2#5)
    (one : Launch s v x.cpu j.site.call base) (two : Launch u w z.cpu j.site.call base)
    (p : Pending base b q j i.val v) (q' : Pending base b q j i.val w)
    (h : j.Admitted b q left fixed base x.cpu i)
    (g : j.Admitted b q right fixed base z.cpu i)
    (l : ParseEntry.Context b left fixed x.cpu) (r : ParseEntry.Context b right fixed z.cpu)
    : ∃ f, ∃ y t : Point, Invoked base space a ta x.cpu l j i f y.cpu y.machine ∧
      Invoked base other d tb z.cpu r j i f t.cpu t.machine := by
  subst right
  obtain ⟨f,y,t,m,n,a,b⟩ := paired space a d ta tb level one two p q' h g l r
  exact ⟨f,⟨y,m⟩,⟨t,n⟩,a,b⟩

def Run (r : Runtime base b q fixed) (tick : Nat) (x : Point) (j : Iteration)
    (i : Fin (j.size q)) (f : Record) (y : Point) :=
  ∃ a : Available r x, Invoked base r.entry.regions r.env tick x.cpu a.parser j i f y.cpu y.machine

theorem Sent.pair {ta tb : Nat} (a : Sent r j i ta x y v) (b' : Sent d j i tb z t w)
    (level : r.top = d.top) (ka kb : Nat) :
    ∃ f u w, Run r ka y j i f u ∧ Run d kb t j i f w := by
  have sp : r.start.reg 2#5 = d.start.reg 2#5 := by
    unfold Runtime.top at level
    bv_omega
  have area : stack r.start = stack d.start := by unfold stack;rw [sp]
  obtain ⟨f,u,o,one,two⟩ := paired_stacks (x := y) (z := t) (i := i) area r.entry.regions
    d.entry.regions r.env d.env ka kb sp a.launch b'.launch a.pending b'.pending
    a.admitted b'.admitted a.incoming.parser b'.incoming.parser
  exact ⟨f,u,o,⟨a.incoming,one⟩,⟨b'.incoming,two⟩⟩

theorem Sent.arrive {ka : Nat} (a : Sent r j i tick x y v) (actual : Run r ka y j i f z) :
    Active r z ∧ Response base b q j i v z.cpu ∧ f.length ≤ limit ∧
      Safe (ownership b (stack r.start) fixed) f := by
  obtain ⟨incoming,run⟩ := actual
  have response := run.response r.entry a.launch
  have kept := incoming.carried.trans run.carried
  obtain ⟨state,system⟩ := run.machine
  have available : Available r z := ⟨kept,incoming.board.of_system system,state⟩
  refine ⟨⟨available,?_⟩,response,run.bounds⟩
  rw [response.restored.stack,← a.launch.sp,a.launch.frame.level]
  rfl

#print axioms AtTest.send
#print axioms Sent.pair
#print axioms Sent.arrive
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
