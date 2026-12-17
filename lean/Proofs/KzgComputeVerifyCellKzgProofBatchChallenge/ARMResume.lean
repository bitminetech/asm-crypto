import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBranch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBeforeCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)


variable {s u : State} {b : Buffers} {q : Request} {base : BitVec 64} {k : Nat}

/-- The caller's live values and cursor survive a nested call. -/
structure Restored (s u : State) : Prop where
  stack : u.sp = s.sp
  live : u.status = .Running
  fixed : FixedCPU s u
  saved0 : u.readReg64 .x19 = s.readReg64 .x19
  saved1 : u.readReg64 .x20 = s.readReg64 .x20
  saved2 : u.readReg64 .x21 = s.readReg64 .x21
  saved3 : u.readReg64 .x22 = s.readReg64 .x22
  saved4 : u.readReg64 .x23 = s.readReg64 .x23
  saved5 : u.readReg64 .x24 = s.readReg64 .x24
  saved6 : u.readReg64 .x25 = s.readReg64 .x25
  saved7 : u.readReg64 .x26 = s.readReg64 .x26
  saved8 : u.readReg64 .x27 = s.readReg64 .x27
  saved9 : u.readReg64 .x28 = s.readReg64 .x28

theorem Working.resume (h : Working s b q k) (rest : Restored s u)
    (mem : b.Stable q s.mem u.mem) :
    Working u b q k ∧ ∀ p : Phase, p ≠ .index → cursor u p = cursor s p := by
  obtain ⟨raw,built,_⟩ := mem.transport h.ready h.payload
  refine ⟨⟨h.ready,raw,built _ h.table,
    rest.saved0.trans h.commitments,
    rest.saved1.trans h.commitmentIndices,
    rest.saved2.trans h.cellIndices,
    rest.saved3.trans h.cells,
    rest.saved4.trans h.proofs,
    rest.saved5.trans h.dest,
    rest.saved6.trans h.result,
    rest.saved7.trans h.m,
    rest.saved8.trans h.n⟩,?_⟩
  intro p ne
  cases p
  all_goals exact rest.saved9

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
    (stable : b.Stable q s.mem u.mem) :
    Working u b q (j.phase.filled q (i+1)) ∧ cursor u j.phase = BitVec.ofNat 64 i := by
  obtain ⟨work,same⟩ := h.resume rest stable
  exact ⟨work,(same _ j.distinct).trans cursorAt⟩

theorem continue_path (j : Iteration) {i : Nat} (lt : i < j.phase.count q)
    (h : Working s b q (j.phase.filled q (i+1))) (cursorAt : cursor s j.phase = BitVec.ofNat 64 i)
    (pc : s.pc = j.site.call.link base) (success : statusWord s = 0) :
    let v := j.site.branch.eval s
    let w := advanceLoop v j.phase
    Path base s [(j.site.branch,s),(j.site.ok,v)] w ∧
      AtHead w b q j.phase (i+1) ∧ Located base (testBlock j.phase) w := by
  obtain ⟨branch,pos,_,_,cur,keep⟩ := j.site.step pc
  rw [StatusSite.dest,if_pos success,j.advance] at pos
  obtain ⟨next,head,back⟩ := Working.next (p := j.phase) (i := i) (keep h)
    ((cur _).trans cursorAt) lt pos
  rw [j.advance]
  exact ⟨branch.append next,head,back⟩

end Iteration

theorem StatusSite.error_path (j : StatusSite) (pc : s.pc = j.call.link base)
    (fail : statusWord s ≠ 0) :
    let u := j.branch.eval s
    Path base s [(j.branch,s)] u ∧ Located base (.leave j.error) u ∧
      Unchanged s u ∧ statusWord u = statusWord s := by
  obtain ⟨path,pos,steady,status,_⟩ := j.step pc
  rw [StatusSite.dest,if_neg fail] at pos
  exact ⟨path,pos,steady,status⟩

#print axioms Working.resume
#print axioms Iteration.recover
#print axioms Iteration.continue_path
#print axioms StatusSite.error_path
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
