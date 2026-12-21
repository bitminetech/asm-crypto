import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open VerifyBlobKzgProofBatch.RISCV64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.RISCV64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : CPU} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)

def Separated (c : Context) (l : Layout) (v : Input) (k : Stack) :=
  ∀ j < byteLength (Calls.bytes .verify),
    let q := c.base + BitVec.ofNat 64 j
    ¬(l.scratch v).Contains q ∧ ¬k.full.Contains q

theorem Site.installed (h : Site c l v u p x i s) (sep : Separated c l v (stack u)) :
    Installed c (result c s) := by
  have start := h.visit.cursor.image
  have cell (j : Nat) (hi : j < byteLength (Calls.bytes .verify)) :
      (result c s).mem.cells (c.base + BitVec.ofNat 64 j) =
        s.mem.cells (c.base + BitVec.ofNat 64 j) := by
    have room := h.visit.bank.room
    exact h.outside _ (fun bad => (sep j hi).1
      ((Columns.usable room.space.valid room.ready 5 (by decide)).inside _
        ((location room h.visit.lt).2.1 _ bad))) (sep j hi).2
  have perm (i : Nat) (hi : i < byteLength (Calls.bytes .verify)) :
      (result c s).mem.perm (c.base + BitVec.ofNat 64 i) =
        s.mem.perm (c.base + BitVec.ofNat 64 i) := by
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

#print axioms Site.installed
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
