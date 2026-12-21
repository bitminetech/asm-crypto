import Proofs.KzgVerifyCellKzgProofBatch.X86ArithmeticLimit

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


open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}


open Challenge.Delivery (arithmeticLimit termCost_eq)

noncomputable def finalCost (img : Crypto.Kzg.CellChallenge.X86_64.Image) (c : Context) (v : Input) :=
  arithmeticLimit img c v + (Packing.cost c + 4 + BlsPairingCheck.X86_64.instructionBound 2) + 9

noncomputable def limit (img : Crypto.Kzg.CellChallenge.X86_64.Image) (c : Context) (v : Input) :=
  budget c v + finalCost img c v

theorem Computed.bound {xs} (h : Computed img rom outer c l v u p ys ps s xs t) :
    xs.length ≤ finalCost img c v := by
  cases h with
  | mk ok _ run =>
    have n := run.bound
    rw [termCost_eq _ ok] at n
    exact n

theorem Journey.bound {xs} (h : Journey img rom outer c l v u xs t) :
    xs.length ≤ limit img c v := by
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

#print axioms Computed.bound
#print axioms Journey.bound
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
