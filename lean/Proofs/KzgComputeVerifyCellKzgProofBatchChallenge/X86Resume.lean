import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Branch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86BeforeCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64} {k : Nat}

/-- The caller's live values and cursor survive a nested call. -/
structure Restored (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp
  live : u.ms = none
  localData : Same (byteView s.mem) (byteView u.mem) (locals s)
  saved0 : u.regs.get .rbx = s.regs.get .rbx
  saved1 : u.regs.get .rbp = s.regs.get .rbp
  saved2 : u.regs.get .r12 = s.regs.get .r12
  saved3 : u.regs.get .r13 = s.regs.get .r13
  saved4 : u.regs.get .r14 = s.regs.get .r14
  saved5 : u.regs.get .r15 = s.regs.get .r15

theorem Working.resume (h : Working s b q k) (rest : Restored s u)
    (mem : b.Stable q (byteView s.mem) (byteView u.mem)) :
    Working u b q k ∧ ∀ p : Phase, p ≠ .index → cursor u p = cursor s p := by
  obtain ⟨raw,built,_⟩ := mem.transport h.ready h.payload
  obtain ⟨frame,m,n,i⟩ := h.keep_locals rest.stack rest.localData
  refine ⟨⟨h.ready,raw,built _ h.table,
    rest.saved0.trans h.commitments,
    rest.saved1.trans h.commitmentIndices,
    rest.saved2.trans h.cellIndices,
    rest.saved3.trans h.cells,
    rest.saved4.trans h.proofs,
    rest.saved5.trans h.dest,m,n,rest.live,frame⟩,?_⟩
  intro p ne
  cases p
  · exact i
  · exact False.elim (ne rfl)
  · exact i
  · exact i

inductive Iteration where
  | commit
  | proof
  | cell

namespace Iteration
def phase : Iteration → Phase
  | .commit => .commit
  | .proof => .proof
  | .cell => .cell

def site : Iteration → StatusSite
  | .commit => .commit
  | .proof => .proof
  | .cell => .cell

theorem distinct (j : Iteration) : j.phase ≠ .index := by cases j <;> decide

theorem advance (j : Iteration) : j.site.ok = nextBlock j.phase := by cases j <;> rfl

theorem recover (j : Iteration) {i : Nat} (h : Working s b q (j.phase.filled q (i+1)))
    (cursorAt : cursor s j.phase = BitVec.ofNat 64 i) (rest : Restored s u)
    (stable : b.Stable q (byteView s.mem) (byteView u.mem)) :
    Working u b q (j.phase.filled q (i+1)) ∧ cursor u j.phase = BitVec.ofNat 64 i := by
  obtain ⟨work,same⟩ := h.resume rest stable
  exact ⟨work,(same _ j.distinct).trans cursorAt⟩

theorem continue_path (j : Iteration) {i : Nat} (lt : i < j.phase.count q)
    (h : Working s b q (j.phase.filled q (i+1))) (cursorAt : cursor s j.phase = BitVec.ofNat 64 i)
    (pc : s.rip = j.site.call.link base) (success : statusWord s = 0) (valid : BranchTargets base) :
    let v := j.site.branch.eval s
    let w := advanceLoop v j.phase
    Path base s [(j.site.branch,s),(j.site.ok,v)] w ∧
      AtHead w b q j.phase (i+1) ∧ Located base (testBlock j.phase) w := by
  obtain ⟨branch,pos,_,_,cur,keep⟩ := j.site.step pc h.live valid
  rw [StatusSite.dest,if_pos success,j.advance] at pos
  obtain ⟨next,head,back⟩ := Working.next (p := j.phase) (i := i) (keep h)
    ((cur _).trans cursorAt) lt pos valid
  rw [j.advance]
  exact ⟨branch.append next,head,back⟩

end Iteration

theorem StatusSite.error_path (j : StatusSite) (pc : s.rip = j.call.link base)
    (fail : statusWord s ≠ 0) (live : s.ms = none) (valid : BranchTargets base) :
    let u := j.branch.eval s
    Path base s [(j.branch,s)] u ∧ Located base (.leave j.error) u ∧
      Unchanged s u ∧ statusWord u = statusWord s := by
  obtain ⟨path,pos,steady,status,_⟩ := j.step pc live valid
  rw [StatusSite.dest,if_neg fail] at pos
  exact ⟨path,pos,steady,status⟩

#print axioms Working.resume
#print axioms Iteration.recover
#print axioms Iteration.continue_path
#print axioms StatusSite.error_path
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
