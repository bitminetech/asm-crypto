import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMRestart
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexBoth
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

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

structure IndexArgs (base : Address) (b : Buffers) (q : Request) (s : State) : Prop where
  work : Working s b q q.m
  pc : AtCall base .indices s
  input : s.readReg64 .x0 = b.cellIndices.data
  count : s.readReg64 .x1 = b.request.base + 16#64

theorem Coupled.indexArgs (c : Coupled (ownership b stk fixed) s u)
    (h : IndexArgs base b q s) :
    IndexArgs base b q u := by
  refine ⟨(c.working h.work).1,c.pc.trans h.pc,(c.regs _).trans h.input,?_⟩
  exact (c.regs _).trans h.count

namespace IndexArgs

def events (pc sp : Address) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+4#64+4#64,sp,sp,[]⟩]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.indicesArgs.offset) sp

theorem observed (s : State) (pos : Located base .indicesArgs s) :
    Block.indicesArgs.trace s = report base (s.sp) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,indicesArgs_bytes]
  rfl

theorem checked (ctx : IndexMark.Context base b stk fixed s) (pos : Located base .indicesArgs s)
    :
    ctx.Checked (report base (s.sp)) (Block.indicesArgs.eval s) := by
  have obs := observed s pos
  rw [← obs]
  refine ctx.block pos ?_ ?_
  · rw [Block.eval,Block.code,indicesArgs_bytes];exact ctx.live
  rw [obs,report,events]
  intro e hit
  rcases List.mem_cons.mp hit with rfl|other
  · exact IndexMark.straight ctx.held _ (by decide +kernel) _ _
  obtain rfl := List.mem_singleton.mp other
  rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact IndexMark.straight ctx.held _ (by decide +kernel) _ _

theorem prepare (a : Active r x) (work : Working x.cpu b q q.m)
    (loc : Located base .indicesArgs x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (report base r.top) y ∧ Active r y ∧
      HeldFrame r.start b x.cpu y.cpu ∧ IndexArgs base b q y.cpu := by
  obtain ⟨_,site,setup,data⟩ := work.indices_args loc
  have ready : IndexArgs base b q (Block.indicesArgs.eval x.cpu) :=
    ⟨data,site,setup.first,setup.second⟩
  have run := checked a.context loc
  obtain ⟨y,path,ok,same⟩ := a.execute tick run setup.stack
  rw [a.level] at path
  have held : HeldFrame r.start b x.cpu (Block.indicesArgs.eval x.cpu) := by
    refine HeldFrame.same b r.start setup.unchanged ?_
    rw [Block.eval,Block.code,indicesArgs_bytes];exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨y,path,ok,held.trans (same.held r.entry),
    same.indexArgs ready⟩

#print axioms prepare
end IndexArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
