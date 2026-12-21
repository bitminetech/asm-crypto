import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationPair

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}
open Crypto.Kzg.BatchImages.IndexCheck (data)
variable {xs reset : List (List Access)} {j : Commitments.Journal} {cs : Cells.Log} {trace : Trace}

def Preserved (c : Context) (l : Layout) (v : Input) (t s : CPU) : Prop :=
  ∃ first, Arrays.Initial c l v t first ∧ Arrays.Keep first s

theorem Keys.preserved (h : Keys c l v t xs j p s) : Preserved c l v t s := by
  obtain ⟨first,start,ran⟩ := h.ran
  exact ⟨first,start.state,ran.success.2⟩

theorem ParsedCells.preserved (h : ParsedCells c l v t xs j p reset cs ys s) :
    Preserved c l v t s := by
  obtain ⟨_,keys,_,ran⟩ := h.ran
  obtain ⟨first,start,keep⟩ := keys.preserved
  exact ⟨first,start,(keep.trans keys.restart.effect.2.1).trans (Cells.success ran).2⟩

theorem Run.preserved (h : Run c l v t trace (.proofs p ys (some ps)) s) :
    Preserved c l v t s := by
  cases h with
  | proofs cells _ ran =>
    obtain ⟨first,start,keep⟩ := cells.preserved
    exact ⟨first,start,(keep.trans cells.restart.effect.2.1).trans (Proofs.success ran).2⟩

structure Inputs (l : Layout) (v : Input) (s : CPU) : Prop where
  settings : s.reg 9 = l.settings
  keys : s.reg 18 = (l.commitments.payload 48 v.commitments.size).base
  indices : s.reg 19 = data l.indices (.cell v)
  cells : s.reg 20 = (l.cells.payload 2048 v.cells.size).base
  proofs : s.reg 21 = (l.proofs.payload 48 v.proofs.size).base
  work : s.reg 22 = l.work + 8
  result : s.reg 23 = l.result
  count : s.reg 24 = BitVec.ofNat 64 v.commitments.size

theorem Run.inputs (h : Run c l v t trace (.proofs p ys (some ps)) s) :
    Inputs l v s := by
  obtain ⟨_,start,_,settings,keys,indices,cells,proofs,work,result,_⟩ := h.preserved
  refine ⟨settings.trans start.args.settings,
    keys.trans start.args.keys,
    indices.trans start.args.indices,
    cells.trans start.args.cells,
    proofs.trans start.args.proofs,
    work.trans start.args.work,
    result.trans start.args.result,?_⟩
  simp only [← h.success.state.size, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms Keys.preserved
#print axioms ParsedCells.preserved
#print axioms Run.preserved
#print axioms Run.inputs
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
