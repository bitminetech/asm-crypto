import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVRestart
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexBoth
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

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

structure IndexArgs (base : Address) (b : Buffers) (q : Request) (s : CPU) : Prop where
  work : Working s b q q.m
  pc : AtCall base .indices s
  input : s.reg 10#5 = b.cellIndices.data
  count : s.reg 11#5 = b.request.base + 16#64

theorem Coupled.indexArgs (c : Coupled (ownership b stk fixed) s u)
    (h : IndexArgs base b q s) :
    IndexArgs base b q u := by
  refine ⟨(c.working h.work).1,c.pc.trans h.pc,(c.regs _).trans h.input,?_⟩
  exact (c.regs _).trans h.count

namespace IndexArgs

def events (pc _sp : Address) : Trace :=
  [[.fetch pc 2],[.fetch (pc+2#64) 4]]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.indicesArgs.offset) sp

theorem observed (s : CPU) (pos : Located base .indicesArgs s) :
    Block.indicesArgs.trace s = report base (s.reg 2#5) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,indicesArgs_bytes]
  rfl

theorem checked (ctx : IndexMark.Context base b stk fixed s) (pos : Located base .indicesArgs s)
    :
    ctx.Checked (report base (s.reg 2#5)) (Block.indicesArgs.eval s) := by
  have obs := observed s pos
  rw [← obs]
  refine ctx.block pos ?_ ?_
  · rw [Block.code,indicesArgs_bytes]
    exact ⟨rfl,rfl,trivial⟩
  rw [obs,report,events]
  have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (i : Nat) (lt : i < 582) => ctx.held i (Nat.lt_of_lt_of_le lt len)
  intro e seen a hit
  rcases List.mem_cons.mp seen with rfl|other
  · obtain rfl := List.mem_singleton.mp hit
    exact IndexMark.fetch held _ 2 (by decide +kernel)
  obtain rfl := List.mem_singleton.mp other
  obtain rfl := List.mem_singleton.mp hit
  rw [BitVec.add_assoc,show 2#64 = BitVec.ofNat 64 2 from rfl,← BitVec.ofNat_add]
  exact IndexMark.fetch held _ 4 (by decide +kernel)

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
    rw [Block.eval,Block.code,indicesArgs_bytes]
    simp (config := {decide := true}) [indicesArgsOps,Crypto.Kzg.FrInverse.RISCV64.run,Crypto.X25519.Invert.RISCV64.scalar,Op.step,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      reg_advance,reg_put]
  exact ⟨y,path,ok,held.trans (same.held r.entry),
    same.indexArgs ready⟩

#print axioms prepare
end IndexArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
