import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInterior
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Validation (Context)
open Initial (records)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Transcript (Randomized)

variable {parent : BorrowScope} {ticks : Nat → Nat} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : CPU}

namespace Initial
noncomputable def limit (parent : BorrowScope) (ctx : Context) (w : Buffers) (n : Nat) :=
  Validation.limit ctx w n +
    RandomStage.limit (records ctx parent) ctx.stack w.scratch n

theorem Support.bound (h : Support parent ticks ctx v w time s)
    {l : Trace} {k : Option Check} (r : Run parent ctx v w time s l u k) :
    l.steps ≤ limit parent ctx w v.blobs.size := by
  cases r with
  | rejected checked _ =>
    exact Nat.le_trans checked.fromZero (Nat.le_add_right _ _)
  | @accepted l i a k u checked rows ref challenge =>
    have stack : i.reg 2 = ctx.stack := h.validate.exit_stack .first checked rfl
    have cost := challenge.bound h.validate.valid h.extent
    rw [stack] at cost
    exact Nat.add_le_add checked.fromZero cost

#print axioms Support.bound
end Initial

namespace Pipeline
noncomputable def limit (parent : BorrowScope) (ctx : Context) (w : Buffers) (n : Nat) :=
  Initial.limit parent ctx w n + Decision.limit (records ctx parent) n

theorem Support.bound (h : Support parent ticks ctx rom v w cfg out time s)
    {l : Trace} {k : Option Check} (r : Run parent ctx rom v w cfg out time s l u k) :
    l.steps ≤ limit parent ctx w v.blobs.size := by
  cases r with
  | rejected init =>
    exact Nat.le_trans (h.first.bound init) (Nat.le_add_right _ _)
  | checked init rows decision =>
    exact Nat.add_le_add (h.first.bound init) (decision.result h.first.validate.valid.ready).2.2.1

#print axioms Support.bound
end Pipeline

namespace Interior
noncomputable def limit (parent : BorrowScope) (ctx : Context) (w : Buffers) (n : Nat) :=
  Pipeline.limit parent ctx w n + 17

theorem exitSize (s : CPU) : (Success.log s).length = 17 := rfl

theorem Support.bound (h : Support parent ticks ctx rom v w cfg out time s)
    {l : Trace} (r : Run parent ctx rom v w cfg out time s l u) :
    l.steps ≤ limit parent ctx w v.blobs.size := by
  cases r with
  | rejected run => exact Nat.le_trans (h.body.bound run) (Nat.le_add_right _ _)
  | checked run exit => exact Nat.add_le_add (h.body.bound run) (exitSize _).le

#print axioms exitSize
#print axioms Support.bound
end Interior
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
