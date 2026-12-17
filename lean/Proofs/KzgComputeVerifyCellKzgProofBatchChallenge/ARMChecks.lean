import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPointLink
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCallSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndex
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : State}

theorem Working.call {len : Nat} {input output : Address} (a : Working s b q k)
    (h : CallSetup s u len input output) :
    Working u b q k ∧ cursor u .cell = cursor s .cell := by
  exact ⟨⟨a.ready,by rw [h.unchanged];exact a.payload,by rw [h.unchanged];exact a.table,
    h.saved0.trans a.commitments,h.saved1.trans a.commitmentIndices,h.saved2.trans a.cellIndices,
    h.saved3.trans a.cells,h.saved4.trans a.proofs,h.saved5.trans a.dest,
    h.saved6.trans a.result,h.saved7.trans a.m,h.saved8.trans a.n⟩,h.saved9⟩

theorem Compared.indices_args (a : Compared s u b q .index q.n) :
    let w := runDecoded indicesArgs u
    CallSetup u w 8 b.cellIndices.data (b.request.base + 16#64) ∧
    Working w b q q.m := by
  have d := a.head.data
  have h := indicesArgs_effect u b d.dest d.cellIndices
  exact ⟨h,(d.call h).1⟩

theorem Compared.parse_args {i : Fin q.n} {base : Address} (a : Compared s u b q .cell i.val)
    (pc : u.pc = base + 336#64) :
    let w := runDecoded parseArgs u
    CallSetup u w 12 (b.cells.item 2048 i.val).base
      (base + BitVec.ofInt 64 arm64CountDelta) ∧
    w.readReg64 .x2 = b.values.base ∧
    Working w b q q.m ∧ cursor w .cell = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨h,out⟩ := parseArgs_effect u b base i.val d.dest d.cells a.head.position pc
  obtain ⟨state,pos⟩ := d.call h
  exact ⟨h,out,state,pos.trans a.head.position⟩

theorem Compared.index_check {i : Fin q.n} (a : Compared s u b q .index i.val)
    (read : u.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    let w := runDecoded (readIndex ++ indexBad) u
    w.pc = u.pc + (if q.commitmentIndices[i.val].toNat < q.m then 12#64 else 312#64) ∧
    Unchanged u w ∧ Working w b q q.m ∧ cursor w .index = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨pc,mem,status,sp,fixed,keep⟩ := index_effect u b q i d.ready.toValid d.payload
    d.commitmentIndices a.head.position d.m read
  dsimp only
  refine ⟨pc,⟨mem,sp,status,fixed⟩,⟨d.ready,by rw [mem];exact d.payload,by rw [mem];exact d.table,
    (keep 19#5 (by decide)).trans d.commitments,
    (keep 20#5 (by decide)).trans d.commitmentIndices,
    (keep 21#5 (by decide)).trans d.cellIndices,
    (keep 22#5 (by decide)).trans d.cells,
    (keep 23#5 (by decide)).trans d.proofs,
    (keep 24#5 (by decide)).trans d.dest,
    (keep 25#5 (by decide)).trans d.result,
    (keep 26#5 (by decide)).trans d.m,
    (keep 27#5 (by decide)).trans d.n⟩,?_⟩
  exact (keep 28#5 (by decide)).trans a.head.position

#print axioms Compared.indices_args
#print axioms Compared.parse_args
#print axioms Compared.index_check
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
