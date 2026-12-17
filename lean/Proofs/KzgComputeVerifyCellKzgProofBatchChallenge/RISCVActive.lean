import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVRuntime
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

variable {x y z : Point}

theorem Active.execute (a : Active r x) (tick : Nat)
    (h : a.context.Checked es u) (level : u.reg 2#5 = x.cpu.reg 2#5) :
    ∃ y, Segment r tick x es y ∧ Active r y ∧ Coupled (ownership b (stack r.start) fixed) u y.cpu := by
  obtain ⟨v,actual⟩ := h.execute tick
  obtain ⟨y,eq,path,available⟩ := a.move actual
    ((actual.same.regs 2#5).trans level)
  exact ⟨y,path,available,by rw [eq];exact actual.same⟩

theorem Active.dispatch (a : Active r x) (tick : Nat)
    {c : CallSite} (pos : AtCall base c x.cpu) :
    ∃ y v, Segment r tick x (c.events base r.top) y ∧ Available r y ∧
      Coupled (ownership b (stack r.start) fixed) x.cpu v ∧ Launch r.start v y.cpu c base := by
  obtain ⟨v,u,same,launch,safe,run⟩ := CallSite.scheduled pos r.entry a.level a.context tick
  obtain ⟨y,eq,path,ok⟩ := a.step (u := u) run safe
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
