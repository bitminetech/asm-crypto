import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeldStep
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Transfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86StatusSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86NextSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}

variable {stk : Region}

def levelKept (s u : Cpu) := u.regs.get .rsp = s.regs.get .rsp

theorem advance_level (j : Iteration) (s : Cpu)
    (live : s.ms = none) (pos : Located base (nextBlock j.phase) s)
    (valid : BranchTargets base) :
    levelKept s (advanceLoop s j.phase) := by
  have back : s.rip + backBytes j.phase = base + BitVec.ofNat 64 (testBlock j.phase).offset := by
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    cases j <;> rfl
  have target : canonical (s.rip + backBytes j.phase) = true := by rw [back];exact valid _
  have unchanged (n : Val) : levelKept s (increment s n) := by
    have regs : (increment s n).regs = s.regs := rfl
    unfold levelKept
    rw [regs]
  cases j with
  | commit => rw [phase,advanceLoop,commit_advance s live target];exact unchanged _
  | proof => rw [phase,advanceLoop,proof_advance s live target];exact unchanged _
  | cell => rw [phase,advanceLoop,cell_advance s live target];exact unchanged _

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
    (h : Pending base b q j i.val v) (ctx : IndexMark.Context base b stk fixed w) (valid : BranchTargets base) :
    ∃ u, ctx.Checked (j.afterTrace base (w.regs.get .rsp) (statusWord w)) u ∧
      Step base b q j i u ∧ u.regs.get .rsp = w.regs.get .rsp ∧ u.ms = none ∧
      ∀ root, EntryData root b q fixed → w.regs.get .rsp = root.regs.get .rsp - 72#64 →
        HeldFrame root b w u := by
  obtain ⟨data,cur⟩ := j.recover h.work h.index r.restored r.stable
  have path := j.site.checked ctx r.link data.live valid
  obtain ⟨_,dest,same,word,cursorAt,keep⟩ := j.site.step r.link data.live valid
  rw [StatusSite.dest] at dest
  unfold afterTrace
  by_cases pass : statusWord w = 0
  · rw [if_pos pass,j.advance] at dest
    rw [if_pos pass]
    have lt : i.val < j.phase.count q := by rw [← j.count_eq data.ready.lengths];exact i.isLt
    have work := keep data
    have pos := (cursorAt j.phase).trans cur
    obtain ⟨_,head,loc⟩ := Working.next (p := j.phase) work pos lt dest valid
    obtain ⟨next,safe⟩ := j.checked_next ctx same dest work pos lt valid
    rw [same.stack] at next safe
    have level := j.advance_level (j.site.branch.eval w) work.live dest valid
    unfold levelKept at level
    refine ⟨_,⟨path.path.append next,?_⟩,.success (r.accepted.mp pass) head loc,
      level.trans same.stack,head.data.live,fun root e aligned =>
        (same.held root b path.path.keeps_platform).trans
          (j.advance_held _ work.live dest valid e (same.stack.trans aligned) next.keeps_platform)⟩
    intro e hit
    rcases List.mem_append.mp hit with first|last
    · exact path.allowed e first
    · exact safe e last
  · rw [if_neg pass] at dest
    rw [if_neg pass,List.append_nil]
    exact ⟨_,path,.failure (fun ok => pass (r.accepted.mpr ok)) data.ready dest
      (by rw [word];exact r.error pass),same.stack,same.live,
      fun root _ _ => same.held root b path.path.keeps_platform⟩

theorem Response.scheduled_after (r : Response base b q j i v w)
    (h : Pending base b q j i.val v) (ctx : IndexMark.Context base b stk fixed w)
    (tick : Nat) (valid : BranchTargets base) :
    ∃ z u, ctx.Executed tick (j.afterTrace base (w.regs.get .rsp) (statusWord w)) z u ∧
      Step base b q j i u ∧ u.regs.get .rsp = v.regs.get .rsp := by
  obtain ⟨z,checked,status,level,_,_⟩ := r.checked_after h ctx valid
  obtain ⟨u,run⟩ := checked.execute tick
  have sub : ∀ p, (locals z).Contains p → stk.Contains p := by
    have eq : locals z = locals w := by rw [locals,locals,level]
    rw [eq]
    exact ctx.inside
  exact ⟨z,u,run,run.same.step status sub,
    (run.same.regs .rsp).trans (level.trans r.restored.stack)⟩

#print axioms after_shared
#print axioms after_bound
#print axioms Response.scheduled_after
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
