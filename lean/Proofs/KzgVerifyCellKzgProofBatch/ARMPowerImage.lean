import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.ARM64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)

def Separated (c : Context) (l : Layout) (v : Input) (k : Stack) :=
  ∀ j < (Calls.program .verify c.base).code.length,
    let q := c.base + BitVec.ofNat 64 j
    ¬(l.scratch v).Contains q ∧ ¬k.full.Contains q

theorem Site.installed (h : Site c l v u p x i s) (sep : Separated c l v (stack u)) :
    Installed c (result c s) := by
  have start := h.visit.cursor.image
  have cell (j : Nat) (hi : j < (Calls.program .verify c.base).code.length) :
      (result c s).mem.cells (c.base + BitVec.ofNat 64 j) =
        s.mem.cells (c.base + BitVec.ofNat 64 j) := by
    have room := h.visit.bank.room
    exact h.outside _ (fun bad => (sep j hi).1
      ((Columns.usable room.space.valid room.ready 5 (by decide)).inside _
        ((location room h.visit.lt).2.1 _ bad))) (sep j hi).2
  exact codeLoaded_of_cells start cell

#print axioms Site.installed
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
