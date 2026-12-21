import Proofs.KzgVerifyCellKzgProofBatch.RISCVArithmeticLimit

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


open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)


variable {img : Crypto.Kzg.CellChallenge.RISCV64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Challenge.Delivery (arithmeticLimit termCost_eq)

noncomputable def finalCost (c : Context) (v : Input) :=
  arithmeticLimit v + (Packing.cost c + 7 + BlsPairingCheck.RISCV64.instructionBound 2) + 17

noncomputable def limit (c : Context) (v : Input) :=
  budget c v + finalCost c v

theorem Computed.bound {xs} (h : Computed img rom outer c l v u p ys ps s xs t) :
    xs.length ≤ finalCost c v := by
  cases h with
  | mk ok _ run =>
    have n := run.bound
    rw [termCost_eq _ ok] at n
    exact n

theorem Journey.bound {xs} (h : Journey img rom outer c l v u xs t) :
    xs.length ≤ limit c v := by
  unfold limit
  cases h with
  | early n _ =>
    rw [Trace.count]
    exact Nat.le_trans n (Nat.le_add_right ..)
  | reject n _ _ _ =>
    rw [List.length_append,Trace.count,nativeEvents,List.length_map,returning_length]
    exact Nat.add_le_add n (Nat.le_trans (show 15 ≤ 17 by decide) (Nat.le_add_left ..))
  | success n _ tail =>
    rw [List.length_append,Trace.count]
    exact Nat.add_le_add n tail.bound

#print axioms Computed.bound
#print axioms Journey.bound
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
