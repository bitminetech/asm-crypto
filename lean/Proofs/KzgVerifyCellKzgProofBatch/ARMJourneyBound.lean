import Proofs.KzgVerifyCellKzgProofBatch.ARMArithmeticLimit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)


variable {img : Crypto.Kzg.CellChallenge.ARM64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}


open Challenge.Delivery (arithmeticLimit termCost_eq)

noncomputable def finalCost (img : Crypto.Kzg.CellChallenge.ARM64.Image) (c : Context) (l : Layout) (v : Input) (u : State) :=
  arithmeticLimit img c l v u + (Packing.cost c + 5 + BlsPairingCheck.ARM64.instructionBound 2) + 9

noncomputable def limit (img : Crypto.Kzg.CellChallenge.ARM64.Image) (c : Context) (l : Layout) (v : Input) (u : State) :=
  budget c v + finalCost img c l v u

theorem Computed.bound {xs} (h : Computed img rom outer c l v u p ys ps s xs t) :
    xs.length ≤ finalCost img c l v u := by
  cases h with
  | mk ok _ run =>
    have n := run.bound
    rw [termCost_eq _ ok] at n
    exact n

theorem Journey.bound {xs} (h : Journey img rom outer c l v u xs t) :
    xs.length ≤ limit img c l v u := by
  unfold limit
  cases h with
  | early n _ =>
    rw [Trace.count]
    exact Nat.le_trans n (Nat.le_add_right ..)
  | reject n _ _ _ =>
    rw [List.length_append,Trace.count,returning_length]
    exact Nat.add_le_add n (Nat.le_trans (show 8 ≤ 9 by decide) (Nat.le_add_left ..))
  | success n _ tail =>
    rw [List.length_append,Trace.count]
    exact Nat.add_le_add n tail.bound

theorem limit_public (same : stack u = stack w) : limit img c l v u = limit img c l v w := by
  unfold limit finalCost arithmeticLimit
  rw [same]

#print axioms limit_public
#print axioms Computed.bound
#print axioms Journey.bound
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
