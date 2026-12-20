import Proofs.KzgVerifyBlobKzgProofBatch.ARMObservations

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Validation (Context)
open Initial (records)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Transcript (Randomized)


open Initialize (Front Route first)
open Interior (Answer)
attribute [local irreducible] first
abbrev Log := Records.Events

def Observed (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : State) (log : Log) (u : State) : Prop :=
  ∃ tr, Run parent ctx rom v w cfg out time s tr u ∧ log = tr.observations

variable {parent : BorrowScope} {link : Address} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : State}

theorem Support.observed (h : Support parent link ctx rom v w cfg out time s)
    (g : Support parent link ctx rom v w cfg out time t) (same : Entrance.Same s t) :
    ∃ log u z, List.length log ≤ limit parent ctx w v.blobs.size ∧
      Observed parent ctx rom v w cfg out time s log u ∧ Observed parent ctx rom v w cfg out time t log z ∧
      Answer v out u ∧ Answer v out z := by
  obtain ⟨l,u,z,size,left,right,p,q⟩ := h.paired g same
  exact ⟨l.observations,u,z,l.observationCount.le.trans size,⟨l,left,rfl⟩,⟨l,right,rfl⟩,p,q⟩

#print axioms Support.observed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey
