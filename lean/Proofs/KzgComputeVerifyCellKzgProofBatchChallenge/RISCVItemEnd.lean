import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHeldStep
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVStatusSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVNextSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}

variable {stk : Region}

def levelKept (s u : CPU) := u.reg 2#5 = s.reg 2#5

theorem advance_level (j : Iteration) (s : CPU) :
    levelKept s (advanceLoop s j.phase) := by
  have unchanged (n : Addr) : levelKept s (increment s 26 n) := by
    unfold levelKept
    simp (config := {decide := true}) [increment,CPU.reg,CPU.put]
  cases j <;> simp only [phase,advanceLoop,commit_advance,proof_advance,cell_advance] <;>
    exact unchanged _

def afterTrace (j : Iteration) (base sp word : Address) : Trace :=
  j.site.events base sp word ++ if word = 0 then j.atNext base sp else []

theorem after_shared (j : Iteration) (base sp x y : Address) (ok : x = 0 ↔ y = 0) :
    j.afterTrace base sp x = j.afterTrace base sp y := by
  rw [afterTrace,afterTrace,j.site.events_equal base sp x y ok]
  simp only [ok]

theorem after_bound (j : Iteration) (base sp word : Address) :
    (j.afterTrace base sp word).length ≤ 4 := by
  unfold afterTrace
  split <;> cases j <;> simp [site,StatusSite.events,atNext,nextEvents]

theorem Response.checked_after (r : Response base b q j i v w)
    (h : Pending base b q j i.val v) (ctx : IndexMark.Context base b stk fixed w) :
    ∃ u, ctx.Checked (j.afterTrace base (w.reg 2#5) (statusWord w)) u ∧
      Step base b q j i u ∧ u.reg 2#5 = w.reg 2#5 ∧
      ∀ root, EntryData root b q fixed →
        HeldFrame root b w u := by
  obtain ⟨data,cur⟩ := j.recover h.work h.index r.restored r.stable
  have path := j.site.checked ctx r.link
  obtain ⟨_,dest,same,word,cursorAt,keep⟩ := j.site.step r.link
  rw [StatusSite.dest] at dest
  unfold afterTrace
  by_cases pass : statusWord w = 0
  · rw [if_pos pass,j.advance] at dest
    rw [if_pos pass]
    have lt : i.val < j.phase.count q := by rw [← j.count_eq data.ready.lengths];exact i.isLt
    have work := keep data
    have pos := (cursorAt j.phase).trans cur
    obtain ⟨_,head,loc⟩ := Working.next (p := j.phase) work pos lt dest
    obtain ⟨next,safe⟩ := j.checked_next ctx same dest
    rw [same.stack] at next safe
    have level := j.advance_level (j.site.branch.eval w)
    unfold levelKept at level
    refine ⟨_,⟨path.path.append next,?_⟩,.success (r.accepted.mp pass) head loc,
      level.trans same.stack,fun root _ =>
        (same.held root b).trans (j.advance_held _ root b)⟩
    intro e hit
    rcases List.mem_append.mp hit with first|last
    · exact path.allowed e first
    · exact safe e last
  · rw [if_neg pass] at dest
    rw [if_neg pass,List.append_nil]
    exact ⟨_,path,.failure (fun ok => pass (r.accepted.mpr ok)) data.ready dest
      (by rw [word];exact r.error pass),same.stack,fun root _ => same.held root b⟩

theorem Response.scheduled_after (r : Response base b q j i v w)
    (h : Pending base b q j i.val v) (ctx : IndexMark.Context base b stk fixed w)
    (tick : Nat) :
    ∃ z u, ctx.Executed tick (j.afterTrace base (w.reg 2#5) (statusWord w)) z u ∧
      Step base b q j i u ∧ u.reg 2#5 = v.reg 2#5 := by
  obtain ⟨z,checked,status,level,_⟩ := r.checked_after h ctx
  obtain ⟨u,run⟩ := checked.execute tick
  exact ⟨z,u,run,run.same.step status,
    (run.same.regs 2#5).trans (level.trans r.restored.stack)⟩

#print axioms after_shared
#print axioms after_bound
#print axioms Response.scheduled_after
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
