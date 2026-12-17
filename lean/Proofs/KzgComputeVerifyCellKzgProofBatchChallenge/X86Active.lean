import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Runtime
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

variable {x y z : Point}

theorem Active.execute (a : Active r x) (tick : Nat)
    (h : a.context.Checked es u) (level : u.regs.get .rsp = x.cpu.regs.get .rsp) (live : u.ms = none) :
    ∃ y, Segment r tick x es y ∧ Active r y ∧ Coupled (ownership b (stack r.start) fixed) u y.cpu := by
  obtain ⟨v,actual⟩ := h.execute tick
  obtain ⟨y,eq,path,available⟩ := a.move actual
    ((actual.same.regs .rsp).trans level) (actual.same.live.trans live)
  exact ⟨y,path,available,by rw [eq];exact actual.same⟩

theorem Active.related (a : Active r x) (eq : u.regs.get .rsp = x.cpu.regs.get .rsp) :
    ∀ p, (locals u).Contains p → (stack r.start).Contains p := by
  have same : locals u = locals x.cpu := by rw [locals,locals,eq]
  rw [same]
  exact a.inside

theorem Active.dispatch (a : Active r x) (tick : Nat)
    {c : CallSite} (pos : AtCall base c x.cpu) :
    ∃ y v, Segment r tick x (c.events base r.top) y ∧ Available r y ∧
      Coupled (ownership b (stack r.start) fixed) x.cpu v ∧ Launch r.start v y.cpu c base := by
  obtain ⟨v,u,same,launch,safe,run⟩ := CallSite.scheduled pos r.entry a.level a.context tick a.live (r.image.target c)
  obtain ⟨y,eq,path,ok⟩ := a.step (u := u) run safe (launch.live.trans (same.live.trans a.live))
  rw [a.level] at path
  exact ⟨y,v,path,ok,same,by rw [eq];exact launch⟩

namespace Iteration
variable {i : Fin (j.size q)}

def AtTest (r : Runtime base b q fixed adx auth) (j : Iteration) (k : Nat) (x : Point) : Prop :=
  Active r x ∧ AtHead x.cpu b q j.phase k ∧ Located base (testBlock j.phase) x.cpu

theorem AtTest.prepare (a : AtTest r j i.val x) (tick : Nat) :
    ∃ y, Segment r tick x (j.beforeTrace base r.top b q i.val) y ∧
      Active r y ∧ Pending base b q j i.val y.cpu := by
  obtain ⟨active,head,pc⟩ := a
  obtain ⟨v,check,pending,level⟩ := j.checked_before i active.context head pc r.image.branches
  obtain ⟨y,path,ok,same⟩ := active.execute tick check level pending.work.live
  rw [active.level] at path
  exact ⟨y,path,ok,same.pending pending (active.related level)⟩

theorem Response.finish (h : Response base b q j i v x.cpu) (active : Active r x)
    (p : Pending base b q j i.val v) (tick : Nat) :
    ∃ y, Segment r tick x (j.afterTrace base r.top (statusWord x.cpu)) y ∧
      Active r y ∧ Step base b q j i y.cpu := by
  obtain ⟨u,check,status,level,live⟩ := h.checked_after p active.context r.image.branches
  obtain ⟨y,path,ok,same⟩ := active.execute tick check level live
  rw [active.level] at path
  exact ⟨y,path,ok,same.step status (active.related level)⟩

theorem AtTest.last (a : AtTest r j (j.size q) x) (tick : Nat) :
    ∃ y, Segment r tick x (j.atTest base r.top q (j.size q)) y ∧ Active r y ∧
      Working y.cpu b q q.m ∧ Located base (afterBlock j.phase) y.cpu := by
  obtain ⟨active,head,pc⟩ := a
  rw [j.count_eq head.data.ready.lengths] at head ⊢
  have check := checked_test active.context head pc r.image.branches
  obtain ⟨_,done,loc,steady⟩ := head.exit pc r.image.branches
  obtain ⟨y,path,ok,same⟩ := active.execute tick check steady.stack done.live
  rw [active.level] at path
  exact ⟨y,path,ok,(same.working done (active.related steady.stack)).1,same.pc.trans loc⟩

#print axioms AtTest.prepare
#print axioms AtTest.last
#print axioms Response.finish
end Iteration
#print axioms Active.dispatch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
