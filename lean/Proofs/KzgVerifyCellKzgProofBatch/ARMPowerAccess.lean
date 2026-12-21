import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerLaunch

import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightGrant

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
open VerifyBlobKzgProofBatch.Weights (Bounds)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

def target (c : Context) := CellRoutine.target call c.base

attribute [local irreducible] args tested launch

theorem Visit.progress (h : Visit c l v (stack u) p x i s) :
    Progress l v x (i+1) (launch c s).mem := by
  have mem : (launch c s).mem = s.mem := by
    have eq (z : State) : (Calls.entered call c.base z).mem = z.mem := rfl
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
  access.invoke h.bounds (by unfold launch Powers.target; rfl)
    (by unfold launch; exact h.ready.1.2.2.2.2.2.2.2.2.2.trans h.cursor.live)

#print axioms Visit.progress
#print axioms Visit.regions
#print axioms Visit.bounds
#print axioms Visit.invoke
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
