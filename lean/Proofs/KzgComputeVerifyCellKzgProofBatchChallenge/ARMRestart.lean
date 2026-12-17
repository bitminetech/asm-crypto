import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMActive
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

inductive Restart where
  | index | proof | cell

namespace Restart

def block : Restart → Block
  | .index => .startIndex
  | .proof => .startProof
  | .cell => .startCell

def phase : Restart → Phase
  | .index => .index
  | .proof => .proof
  | .cell => .cell

def events (pc sp : Address) : Restart → Trace := fun _ => [⟨pc,pc+4#64,sp,sp,[]⟩]

def report (d : Restart) (base sp : Address) : Trace :=
  d.events (base + BitVec.ofNat 64 d.block.offset) sp

theorem length (d : Restart) (base sp : Address) : (d.report base sp).length = 1 := by
  cases d <;> rfl

theorem observed (d : Restart) (pos : Located base d.block s) :
    d.block.trace s = d.report base (s.sp) := by
  unfold Located at pos
  rw [report,← pos]
  cases d <;> simp only [block,Block.trace,Block.code,startIndex_bytes,startProof_bytes,startCell_bytes] <;> rfl

theorem progress (d : Restart) (work : Working s b q q.m) (pos : Located base d.block s) :
    let u := d.block.eval s
    AtHead u b q d.phase 0 ∧ Located base (testBlock d.phase) u := by
  unfold Located at pos
  cases d with
  | index =>
    obtain ⟨head,pc⟩ := work.startIndex
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl
  | proof =>
    obtain ⟨head,pc⟩ := work.startProof
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl
  | cell =>
    obtain ⟨head,pc⟩ := work.startCell
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl

theorem checked (d : Restart) (ctx : IndexMark.Context base b stk fixed s)
    (pos : Located base d.block s) :
    ctx.Checked (d.report base (s.sp)) (d.block.eval s) := by
  rw [← d.observed pos]
  refine ctx.block pos ?_ ?_
  · cases d <;> simp only [block,Block.eval,Block.code,startIndex_effect,startProof_effect,startCell_effect] <;>
      exact ctx.live
  rw [d.observed pos,report,events]
  intro e hit
  obtain rfl := List.mem_singleton.mp hit
  exact IndexMark.straight ctx.held _ (by cases d <;> decide +kernel) _ _

theorem effect (d : Restart) {root : State} :
    (d.block.eval s).sp = s.sp ∧ HeldFrame root b s (d.block.eval s) := by
  cases d <;> simp only [block,Block.eval,Block.code,startIndex_effect,startProof_effect,startCell_effect] <;>
    exact ⟨rfl,HeldFrame.same b root rfl ⟨rfl,rfl,rfl,rfl⟩⟩

theorem execute_reset (d : Restart) {x : Point} (a : Active r x) (tick : Nat)
    (work : Working x.cpu b q q.m) (pos : Located base d.block x.cpu) :
    ∃ y, Segment r tick x (d.report base r.top) y ∧ Active r y ∧
      HeldFrame r.start b x.cpu y.cpu ∧ AtHead y.cpu b q d.phase 0 ∧
      Located base (testBlock d.phase) y.cpu := by
  have h := d.checked a.context pos
  obtain ⟨head,loc⟩ := d.progress work pos
  obtain ⟨level,held⟩ := d.effect (root := r.start) (s := x.cpu) (b := b)
  obtain ⟨y,path,active,same⟩ := a.execute tick h level
  rw [a.level] at path
  exact ⟨y,path,active,held.trans (same.held r.entry),
    same.head head,same.pc.trans loc⟩

#print axioms checked
#print axioms execute_reset
end Restart
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
