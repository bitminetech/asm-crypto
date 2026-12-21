import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationPair

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}
open Crypto.Kzg.BatchImages.IndexCheck (data)
variable {xs reset : List Event} {j : Commitments.Journal} {cs : Cells.Log} {trace : Trace}

def Preserved (c : Context) (l : Layout) (v : Input) (t s : Cpu) : Prop :=
  ∃ first, Arrays.Initial c l v t first ∧ Arrays.Keep first s

theorem Keys.preserved (h : Keys c l v t xs j p s) : Preserved c l v t s := by
  obtain ⟨first,start,ran⟩ := h.ran
  exact ⟨first,start.state,ran.success.2⟩

theorem ParsedCells.preserved (h : ParsedCells c l v t xs j p reset cs ys s) (a : Resources c l v t) :
    Preserved c l v t s := by
  obtain ⟨_,keys,_,ran⟩ := h.ran
  obtain ⟨first,start,keep⟩ := keys.preserved
  exact ⟨first,start,(keep.trans (keys.restart a).effect.2.1).trans (Cells.success ran).2⟩

theorem Run.preserved (h : Run c l v t trace (.proofs p ys (some ps)) s) (a : Resources c l v t) :
    Preserved c l v t s := by
  cases h with
  | proofs cells _ ran =>
    obtain ⟨first,start,keep⟩ := cells.preserved a
    exact ⟨first,start,(keep.trans (cells.restart a).effect.2.1).trans (Proofs.success ran).2⟩

structure Inputs (l : Layout) (v : Input) (s : Cpu) : Prop where
  settings : s.regs.get .rbx = l.settings
  keys : s.regs.get .rbp = (l.commitments.payload 48 v.commitments.size).base
  indices : s.regs.get .r12 = data l.indices (.cell v)
  cells : s.regs.get .r13 = (l.cells.payload 2048 v.cells.size).base
  proofs : s.regs.get .r14 = (l.proofs.payload 48 v.proofs.size).base
  work : s.regs.get .r15 = l.work + 8
  count : Rows.count s = BitVec.ofNat 64 v.commitments.size

theorem Run.inputs (h : Run c l v t trace (.proofs p ys (some ps)) s) (a : Resources c l v t) :
    Inputs l v s := by
  obtain ⟨_,start,_,settings,keys,indices,cells,proofs,work,_⟩ := h.preserved a
  refine ⟨settings.trans start.args.settings,
    keys.trans start.args.keys,
    indices.trans start.args.indices,
    cells.trans start.args.cells,
    proofs.trans start.args.proofs,
    work.trans start.args.work,?_⟩
  simp only [← h.success.state.size, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms Keys.preserved
#print axioms ParsedCells.preserved
#print axioms Run.preserved
#print axioms Run.inputs
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
