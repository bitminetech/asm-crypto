import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPointLink
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCallSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndex
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : CPU}

theorem Working.call {len : Nat} {input output : Address} (a : Working s b q k)
    (h : CallSetup s u len input output) :
    Working u b q k ∧ cursor u .cell = cursor s .cell := by
  exact ⟨⟨a.ready,by rw [h.unchanged];exact a.payload,by rw [h.unchanged];exact a.table,
    h.saved0.trans a.commitments,h.saved1.trans a.commitmentIndices,h.saved2.trans a.cellIndices,
    h.saved3.trans a.cells,h.saved4.trans a.proofs,h.saved5.trans a.dest,
    h.saved6.trans a.result,h.saved7.trans a.m,h.saved8.trans a.n⟩,h.saved9⟩

theorem Compared.indices_args (a : Compared s u b q .index q.n) :
    let w := run indicesArgs u
    CallSetup u w 6 b.cellIndices.data (b.request.base + 16#64) ∧
    Working w b q q.m := by
  have d := a.head.data
  have h := indicesArgs_effect u b d.dest d.cellIndices
  exact ⟨h,(d.call h).1⟩

theorem Compared.parse_args {i : Fin q.n} {base : Address} (a : Compared s u b q .cell i.val)
    (pc : u.pc = base + 288#64) :
    let w := run parseArgs u
    CallSetup u w 18 (b.cells.item 2048 i.val).base
      (base + BitVec.ofInt 64 riscvCountDelta) ∧
    w.reg 12#5 = b.values.base ∧
    Working w b q q.m ∧ cursor w .cell = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨h,out⟩ := parseArgs_effect u b base i.val d.dest d.cells a.head.position pc
  obtain ⟨state,pos⟩ := d.call h
  exact ⟨h,out,state,pos.trans a.head.position⟩

theorem Compared.index_check {i : Fin q.n} (a : Compared s u b q .index i.val) :
    let w := run (readIndex ++ indexBad) u
    w.pc = u.pc + (if q.commitmentIndices[i.val].toNat < q.m then 14#64 else 298#64) ∧
    Unchanged u w ∧ Working w b q q.m ∧ cursor w .index = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨pc,mem,keep⟩ := index_effect u b q i d.ready.toValid d.payload
    d.commitmentIndices a.head.position d.m
  dsimp only
  refine ⟨pc,⟨mem,keep 2#5 (by decide),keep 3#5 (by decide),keep 4#5 (by decide)⟩,⟨d.ready,by rw [mem];exact d.payload,by rw [mem];exact d.table,
    (keep 9#5 (by decide)).trans d.commitments,
    (keep 18#5 (by decide)).trans d.commitmentIndices,
    (keep 19#5 (by decide)).trans d.cellIndices,
    (keep 20#5 (by decide)).trans d.cells,
    (keep 21#5 (by decide)).trans d.proofs,
    (keep 22#5 (by decide)).trans d.dest,
    (keep 23#5 (by decide)).trans d.result,
    (keep 24#5 (by decide)).trans d.m,
    (keep 25#5 (by decide)).trans d.n⟩,?_⟩
  exact (keep 6#5 (by decide)).trans a.head.position

#print axioms Compared.indices_args
#print axioms Compared.parse_args
#print axioms Compared.index_check
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
