import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerTurn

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

attribute [local irreducible] args tested launch result advance next

variable {w first other : State} {log prior : Log}

def length (n : Nat) := (n-1) * cycleCost + 2

inductive Loop (c : Context) (l : Layout) (v : Input) (u : State) (p : Prefix)
    (x : Fr) (first : State) : Log → State → Prop where
  | finish {i s prior tail} (reach : Reach c l v u p x first i s prior)
      (eq : i+1 = v.commitments.size) (last : Path c s tail (tested s))
      (size : tail.length = 2) :
      Loop c l v u p x first (prior ++ tail) (tested s)

theorem Loop.done (h : Loop c l v u p x first log s) : Done c l v (stack u) p x s := by
  cases h with
  | finish reach eq _ _ => exact reach.cursor.done eq

theorem Loop.steps (h : Loop c l v u p x first log s) : log.length = length v.commitments.size := by
  cases h with
  | finish reach eq _ n =>
    rw [List.length_append,reach.length,n,length,← eq,Nat.add_sub_cancel]

theorem Loop.keep (h : Loop c l v u p x first log s) : Arrays.Keep first s := by
  cases h with
  | finish reach _ _ _ => exact reach.keep.trans reach.cursor.effect.1

theorem Loop.outside (h : Loop c l v u p x first log s) (q : Address)
    (stackFree : ¬(stack u).full.Contains q) (free : ¬(Columns.area l v 5).Contains q) :
    s.mem.cells q = first.mem.cells q := by
  cases h with
  | finish reach _ _ _ =>
    rw [reach.cursor.effect.2.1]
    exact reach.outside q stackFree free

private theorem finishPair (_a : Supply c l v u p x first) (_b : Supply c l v w p x other)
    (same : stack u = stack w) (h : Reach c l v u p x first i s prior)
    (g : Reach c l v w p x other i t prior) (eq : i+1 = v.commitments.size) :
    ∃ log f z, Loop c l v u p x first log f ∧ Loop c l v w p x other log z := by
  have rg := g.cursor
  rw [← same] at rg
  obtain ⟨tail,l,r,n⟩ := h.cursor.pair rg
  exact ⟨_,_,_,.finish h eq l n,.finish g eq r n⟩

theorem Supply.complete (a : Supply c l v u p x first) (b : Supply c l v w p x other)
    (same : stack u = stack w) (fuel : Nat) (h : Reach c l v u p x first i s prior)
    (g : Reach c l v w p x other i t prior) (budget : v.commitments.size ≤ i+1+fuel) :
    ∃ log f z, Loop c l v u p x first log f ∧ Loop c l v w p x other log z := by
  induction fuel generalizing i s t prior with
  | zero =>
    exact finishPair a b same h g (Nat.le_antisymm h.cursor.data.bound budget)
  | succ n ih =>
    by_cases lt : i+1 < v.commitments.size
    · obtain ⟨head,body,tail,left,right⟩ := a.step b same h g lt
      exact ih (.step h left) (.step g right) (by omega)
    · exact finishPair a b same h g (Nat.le_antisymm h.cursor.data.bound (Nat.le_of_not_lt lt))

theorem Supply.paired (a : Supply c l v u p x first) (b : Supply c l v w p x other)
    (same : stack u = stack w) (h : Cursor c l v (stack u) p x 1 first)
    (g : Cursor c l v (stack w) p x 1 other) :
    ∃ log f z, Loop c l v u p x first log f ∧ Loop c l v w p x other log z ∧
      log.length = length v.commitments.size ∧
      Done c l v (stack u) p x f ∧ Done c l v (stack w) p x z := by
  obtain ⟨es,f,z,l,r⟩ := a.complete b same v.commitments.size (.start h) (.start g) (by omega)
  exact ⟨es,f,z,l,r,l.steps,l.done,r.done⟩

#print axioms Loop.done
#print axioms Loop.steps
#print axioms Loop.keep
#print axioms Loop.outside
#print axioms Supply.complete
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
