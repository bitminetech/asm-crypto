import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerLaunch

import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightGrant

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
open VerifyBlobKzgProofBatch.Weights (Bounds)
open VerifyBlobKzgProofBatch.RISCV64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : CPU} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

def target (c : Context) := CellRoutine.target call c.base

attribute [local irreducible] args tested launch

theorem Visit.frame (h : Visit c l v (stack u) p x i s) :
    (stackRegion (launch c s)).Valid ∧ (stackRegion (launch c s)).Disjoint (l.scratch v) := by
  have space := h.cursor.bank.room.space
  have eq : (launch c s).reg 2 = (stack u).child := by
    rw [h.fields.2.2.2.1];simp [Stack.child,stack]
  have depth : 80 ≤ (stack u).depth := by change _ ≤ 3776;decide
  unfold stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
  rw [eq]
  exact ⟨Stack.child_valid space.room depth,
    fun q hit => space.scratch q ⟨Stack.child_in space.room depth q hit.1,hit.2⟩⟩

theorem Visit.progress (h : Visit c l v (stack u) p x i s) :
    Progress l v x (i+1) (launch c s).mem := by
  have mem : (launch c s).mem = s.mem := by
    have eq (z : CPU) : (Calls.entered call c.base z).mem = z.mem := by
      simp (config := {decide := true}) [Calls.entered,CPU.put]
    unfold launch
    rw [eq,h.ready.2.1]
  rw [mem]; exact h.cursor.data

theorem Visit.regions (h : Visit c l v k p x i s) :
    leftRegion (launch c s) = cell l v i ∧
    rightRegion (launch c s) = Transcript.field l v ∧
    resultRegion (launch c s) = cell l v (i+1) := by
  obtain ⟨a,b,d,_⟩ := h.fields
  exact ⟨congrArg (fun q => (⟨q,32⟩ : Region)) a,congrArg (fun q => (⟨q,32⟩ : Region)) b,
    congrArg (fun q => (⟨q,32⟩ : Region)) d⟩

theorem Visit.bounds (h : Visit c l v (stack u) p x i s) :
    Bounds (l.scratch v) (leftRegion (launch c s)) (rightRegion (launch c s))
      (resultRegion (launch c s)) (launch c s).mem := by
  rw [h.regions.1,h.regions.2.1,h.regions.2.2]
  exact h.progress.bounds h.cursor.bank.room h.lt

def Visit.invoke (h : Visit c l v (stack u) p x i s)
    (access : MulAccess (l.scratch v) (Powers.target c) (launch c s)) : Invocation (Powers.target c) :=
  access.invoke h.bounds (by unfold launch Powers.target; rfl) h.frame

#print axioms Visit.frame
#print axioms Visit.progress
#print axioms Visit.regions
#print axioms Visit.bounds
#print axioms Visit.invoke
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
