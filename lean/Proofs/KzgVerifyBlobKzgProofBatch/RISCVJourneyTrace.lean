import Proofs.KzgVerifyBlobKzgProofBatch.RISCVObservations

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Validation (Context)
open Initial (records)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Transcript (Randomized)


open Initialize (Front Route first)
open Interior (Answer)
attribute [local irreducible] first
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)

def Observed (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : CPU) (log : Log) (u : CPU) : Prop :=
  ∃ tr, Run parent ctx rom v w cfg out time s tr u ∧ log = tr.observations

variable {parent : BorrowScope} {ticks : Nat → Nat} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : CPU}

theorem Support.observed (h : Support parent ticks ctx rom v w cfg out time s)
    (g : Support parent ticks ctx rom v w cfg out time t) (same : Entrance.Same s t) :
    ∃ log u z, List.length log ≤ limit parent ctx w v.blobs.size ∧
      Observed parent ctx rom v w cfg out time s log u ∧ Observed parent ctx rom v w cfg out time t log z ∧
      Answer v out u ∧ Answer v out z := by
  obtain ⟨l,u,z,size,left,right,p,q⟩ := h.paired g same
  exact ⟨l.observations,u,z,l.observationCount.le.trans size,⟨l,left,rfl⟩,⟨l,right,rfl⟩,p,q⟩

#print axioms Support.observed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey
