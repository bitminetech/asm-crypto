import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region)
variable {s u v w z t : CPU} {b : Buffers} {q : Request} {base : Address}
    {stk : Region} {fixed : Region → Prop}

theorem Working.indices_args (d : Working s b q q.m) (pos : Located base .indicesArgs s) :
    let v := run indicesArgs s
    Path base s [(.indicesArgs,s)] v ∧ AtCall base .indices v ∧
    CallSetup s v 6 b.cellIndices.data (b.request.base + 16#64) ∧ Working v b q q.m := by
  have h := indicesArgs_effect s b d.dest d.cellIndices
  refine ⟨Walk.one pos,?_,h,(d.call h).1⟩
  unfold Located at pos
  unfold AtCall
  rw [h.pc,pos,BitVec.add_assoc]
  rfl

theorem IndexMark.Finished.bad {i : Fin q.n} (h : Finished base b q stk fixed s (some i) u)
    (points : Scanned q.commitOK none) (invalid : Scanned q.indexOK (some i)) :
    Located base (.leave .badIndex) u ∧ reference b.scratch.bytes q = (17,none) :=
  ⟨h.site,(Rejection.index points i invalid).result h.work.ready⟩

theorem Launch.indices_observation (_a : Launch s v u .indices base)
    (_d : Launch t w z .indices base) (_level : s.reg 2#5 = t.reg 2#5)
    (b : Buffers) (q : Request) :
    IndexEntry.publicTrace b q (CallSite.indices.target base) =
    IndexEntry.publicTrace b q (CallSite.indices.target base) := by
  rfl

#print axioms Working.indices_args
#print axioms IndexMark.Finished.bad
#print axioms Launch.indices_observation
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
