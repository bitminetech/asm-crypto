import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeFrame

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
open Crypto.X86_64 (byteView byteView_read64)

attribute [local irreducible] launch cpu

def Text (j : Delivery image h outer) :=
  ∀ i < byteLength (Calls.bytes c.adx .verify),
    let q := c.base + BitVec.ofNat 64 i
    outer.protected q ∧ ¬j.child.scope.exclusive q

theorem Segment.installed (seg : Segment j xs log out) (text : j.Text) :
    Blocks.Installed c out := by
  have start := seg.setup.keeps_code c.text h.path.done.image
  intro i hi
  exact (congrArg UInt8.ofBitVec (seg.keeps _ (text i hi).1 (text i hi).2)).trans (start i hi)

theorem Segment.bindings (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Rows.Bindings l v u out p.keys.size := by
  have b := h.path.done.state.bind
  obtain ⟨stackEq,_,keys,_,cells,proofs,_⟩ := seg.saved
  refine ⟨stackEq.trans b.sp,keys.trans b.keys,cells.trans b.cells,proofs.trans b.proofs,?_,?_⟩
  · intro i
    exact (seg.slot held (8 * i.val) (by omega)).trans (b.columns i)
  · exact (seg.slot held 88 (by decide)).trans b.kept

theorem Segment.gate (seg : Segment j xs log out) (text : j.Text)
    (held : j.Held (stack u).localFrame) (target : X86.canonical (c.base + 924#64) = true)
    (test : Powers.Grants c .status out) (read : Powers.Grants c .empty (Powers.checkedStatus out)) :
    Powers.Gate c v.commitments.size out := by
  refine ⟨seg.returned.2,seg.installed text,seg.returned.1,?_,seg.result.live,target,test,read⟩
  have eq : Rows.count out = Rows.count s := by
    rw [Rows.count,Rows.count,seg.saved.1,h.path.done.state.bind.sp,byteView_read64,byteView_read64]
    exact seg.slot held 112 (by decide)
  exact (congrArg BitVec.toNat eq).trans h.path.done.state.size

#print axioms Segment.installed
#print axioms Segment.bindings
#print axioms Segment.gate
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
