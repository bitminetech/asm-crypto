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

def events (pc _sp : Address) : Restart → Trace := fun _ => [[.fetch pc 2]]

def report (d : Restart) (base sp : Address) : Trace :=
  d.events (base + BitVec.ofNat 64 d.block.offset) sp

theorem length (d : Restart) (base sp : Address) : (d.report base sp).length = 1 := by
  cases d <;> rfl

theorem observed (d : Restart) (pos : Located base d.block s) :
    d.block.trace s = d.report base (s.reg 2#5) := by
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
    ctx.Checked (d.report base (s.reg 2#5)) (d.block.eval s) := by
  rw [← d.observed pos]
  refine ctx.block pos ?_ ?_
  · cases d <;> simp only [block,Block.code,startIndex_bytes,startProof_bytes,startCell_bytes] <;>
      exact ⟨rfl,trivial⟩
  rw [d.observed pos,report,events]
  have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (i : Nat) (lt : i < 582) => ctx.held i (Nat.lt_of_lt_of_le lt len)
  intro e seen a hit
  obtain rfl := List.mem_singleton.mp seen
  obtain rfl := List.mem_singleton.mp hit
  exact IndexMark.fetch held _ 2 (by cases d <;> decide +kernel)

theorem effect (d : Restart) {root : CPU} :
    (d.block.eval s).reg 2#5 = s.reg 2#5 ∧ HeldFrame root b s (d.block.eval s) := by
  cases d <;> simp only [block,Block.eval,Block.code,startIndex_effect,startProof_effect,startCell_effect] <;>
    refine ⟨?_,HeldFrame.same b root rfl ?_⟩ <;>
    simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance]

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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
