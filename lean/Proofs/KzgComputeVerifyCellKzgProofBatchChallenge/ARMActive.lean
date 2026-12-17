import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMRuntime
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z : Point}

theorem replay_live (path : ReplayAt base s es u) : u.status = .Running := by
  induction path with
  | nil _ live => exact live
  | step _ _ _ _ _ ih => exact ih

theorem Active.execute (a : Active r x) (tick : Nat)
    (h : a.context.Checked es u) (level : u.sp = x.cpu.sp) :
    ∃ y, Segment r tick x es y ∧ Active r y ∧ Coupled (ownership b (stack r.start) fixed) u y.cpu := by
  obtain ⟨v,actual⟩ := h.execute tick
  obtain ⟨y,eq,path,available⟩ := a.move actual
    (actual.same.stack.trans level) (actual.same.status.trans (replay_live h.path))
  exact ⟨y,path,available,by rw [eq];exact actual.same⟩

theorem Active.dispatch (a : Active r x) (tick : Nat)
    {c : CallSite} (pos : AtCall base c x.cpu) :
    ∃ y v, Segment r tick x (c.events base r.top) y ∧ Available r y ∧
      Coupled (ownership b (stack r.start) fixed) x.cpu v ∧ Launch r.start v y.cpu c base := by
  obtain ⟨v,u,same,launch,safe,run⟩ := CallSite.scheduled pos r.entry a.level a.context tick
  obtain ⟨y,eq,path,ok⟩ := a.step (u := u) run safe (launch.status.trans (same.status.trans a.live))
  rw [a.level] at path
  exact ⟨y,v,path,ok,same,by rw [eq];exact launch⟩

namespace Iteration
variable {i : Fin (j.size q)}

def AtTest (r : Runtime base b q fixed) (j : Iteration) (k : Nat) (x : Point) : Prop :=
  Active r x ∧ AtHead x.cpu b q j.phase k ∧ Located base (testBlock j.phase) x.cpu

theorem AtTest.prepare (a : AtTest r j i.val x) (tick : Nat) :
    ∃ y, Segment r tick x (j.beforeTrace base r.top b q i.val) y ∧
      Active r y ∧ HeldFrame r.start b x.cpu y.cpu ∧ Pending base b q j i.val y.cpu := by
  obtain ⟨active,head,pc⟩ := a
  obtain ⟨v,check,pending,level,held⟩ := j.checked_before i active.context head pc
  obtain ⟨y,path,ok,same⟩ := active.execute tick check level
  rw [active.level] at path
  exact ⟨y,path,ok,(held _ r.entry).trans (same.held r.entry),
    same.pending pending⟩

theorem Response.finish (h : Response base b q j i v x.cpu) (active : Active r x)
    (p : Pending base b q j i.val v) (tick : Nat) :
    ∃ y, Segment r tick x (j.afterTrace base r.top (statusWord x.cpu)) y ∧
      Active r y ∧ HeldFrame r.start b x.cpu y.cpu ∧ Step base b q j i y.cpu := by
  obtain ⟨u,check,status,level,held⟩ := h.checked_after p active.context
  obtain ⟨y,path,ok,same⟩ := active.execute tick check level
  rw [active.level] at path
  exact ⟨y,path,ok,(held _ r.entry).trans (same.held r.entry),
    same.step status⟩

theorem AtTest.last (a : AtTest r j (j.size q) x) (tick : Nat) :
    ∃ y, Segment r tick x (j.atTest base r.top q (j.size q)) y ∧ Active r y ∧
      HeldFrame r.start b x.cpu y.cpu ∧ Working y.cpu b q q.m ∧ Located base (afterBlock j.phase) y.cpu := by
  obtain ⟨active,head,pc⟩ := a
  rw [j.count_eq head.data.ready.lengths] at head ⊢
  have check := checked_test active.context head pc
  obtain ⟨_,done,loc,steady⟩ := head.exit pc
  obtain ⟨y,path,ok,same⟩ := active.execute tick check steady.stack
  rw [active.level] at path
  exact ⟨y,path,ok,(steady.held r.start b).trans (same.held r.entry),
    (same.working done).1,same.pc.trans loc⟩

#print axioms AtTest.prepare
#print axioms AtTest.last
#print axioms Response.finish
end Iteration
#print axioms Active.dispatch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
