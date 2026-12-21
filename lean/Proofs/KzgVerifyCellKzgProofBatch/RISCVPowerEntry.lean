import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeFrame

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)

attribute [local irreducible] launch cpu

def Text (j : Delivery image h outer) :=
  ∀ i < byteLength (Calls.bytes .verify),
    let q := c.base + BitVec.ofNat 64 i
    outer.protected q ∧ ¬j.child.scope.exclusive q

theorem Segment.installed (seg : Segment j xs log out) (text : j.Text) :
    Blocks.Installed c out.1 := by
  have start := Blocks.keep seg.setup h.path.done.image
  have cell (i : Nat) (hi : i < byteLength (Calls.bytes .verify)) :
      out.1.mem.cells (c.base + BitVec.ofNat 64 i) =
        (launch c s).mem.cells (c.base + BitVec.ofNat 64 i) := by
    have eq := seg.result.keeps _ (text i hi).1 (text i hi).2
    rw [j.machine] at eq
    exact eq
  have perm (i : Nat) (hi : i < byteLength (Calls.bytes .verify)) :
      out.1.mem.perm (c.base + BitVec.ofNat 64 i) =
        (launch c s).mem.perm (c.base + BitVec.ofNat 64 i) := by
    unfold Arm64.Memory.perm
    rw [cell i hi]
  refine ⟨⟨?_,?_⟩,start.2.align,(allPerm_true_iff _ _ _ _).mpr ?_⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cell i hi))).trans (start.1.bytes i hi)
  · intro i hi
    simpa only [perm i hi] using start.1.readOnly i hi
  · intro i hi
    rw [perm i hi]
    exact (allPerm_true_iff _ _ _ _).mp start.2.executable i hi

theorem Segment.bindings (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Rows.Bindings l v u out.1 p.keys.size := by
  have b := h.path.done.state.bind
  obtain ⟨stackEq,_,keys,_,cells,proofs,_⟩ := seg.saved
  refine ⟨stackEq.trans b.sp,keys.trans b.keys,cells.trans b.cells,proofs.trans b.proofs,?_,?_⟩
  · intro i
    exact (seg.slot held (8 * i.val) (by omega)).trans (b.columns i)
  · exact (seg.slot held 88 (by decide)).trans b.kept

theorem Segment.gate (seg : Segment j xs log out) (text : j.Text) :
    Powers.Gate c v.commitments.size out.1 := by
  refine ⟨seg.returned.2,seg.installed text,seg.returned.1,?_⟩
  exact (congrArg BitVec.toNat seg.saved.2.2.2.2.2.2.2.2).trans h.path.done.state.size

#print axioms Segment.installed
#print axioms Segment.bindings
#print axioms Segment.gate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
