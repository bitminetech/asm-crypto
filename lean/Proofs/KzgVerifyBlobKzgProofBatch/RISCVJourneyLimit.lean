import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInteriorLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVJourney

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

variable {parent : BorrowScope} {ticks : Nat → Nat} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : CPU} {tr : Trace}

noncomputable def limit (parent : BorrowScope) (ctx : Context) (w : Buffers) (n : Nat) :=
  Entrance.count .save + Entrance.Bound + 29 + Interior.limit parent ctx w n

theorem Support.bound (h : Support parent ticks ctx rom v w cfg out time s)
    (run : Run parent ctx rom v w cfg out time s tr u) :
    tr.steps ≤ limit parent ctx w v.blobs.size := by
  cases run with
  | early path =>
    exact Nat.le_trans (Nat.le_trans path.bound (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  | full path body => exact Nat.add_le_add path.2.1 ((h.body path).bound body)

theorem Support.paired (h : Support parent ticks ctx rom v w cfg out time s)
    (g : Support parent ticks ctx rom v w cfg out time t) (same : Entrance.Same s t) :
    ∃ l u z, Trace.steps l ≤ limit parent ctx w v.blobs.size ∧
      Run parent ctx rom v w cfg out time s l u ∧ Run parent ctx rom v w cfg out time t l z ∧
      Answer v out u ∧ Answer v out z := by
  obtain ⟨l,u,z,left,right,p,q⟩ := h.pair g same
  exact ⟨l,u,z,h.bound left,left,right,p,q⟩

#print axioms Support.bound
#print axioms Support.paired
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey
