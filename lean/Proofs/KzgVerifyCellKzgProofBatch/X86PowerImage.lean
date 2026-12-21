import Proofs.KzgVerifyCellKzgProofBatch.X86PowerRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)

def Separated (c : Context) (l : Layout) (v : Input) (k : Stack) :=
  ∀ j < byteLength (Calls.bytes c.adx .verify),
    let q := c.base + BitVec.ofNat 64 j
    ¬(l.scratch v).Contains q ∧ ¬k.full.Contains q

theorem Site.installed (h : Site c l v u p x i s) (sep : Separated c l v (stack u)) :
    Installed c (result c s) := by
  have start := h.visit.cursor.image
  have cell (j : Nat) (hi : j < byteLength (Calls.bytes c.adx .verify)) :
      (byteView (result c s).mem).cells (c.base + BitVec.ofNat 64 j) =
        (byteView s.mem).cells (c.base + BitVec.ofNat 64 j) := by
    have room := h.visit.bank.room
    exact h.outside _ (fun bad => (sep j hi).1
      ((Columns.usable room.space.valid room.ready 5 (by decide)).inside _
        ((location room h.visit.lt).2.1 _ bad))) (sep j hi).2
  intro j hi
  have eq := read8_of_cell _ (cell j hi)
  rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at eq
  exact (congrArg UInt8.ofBitVec eq).trans (start j hi)

#print axioms Site.installed
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
