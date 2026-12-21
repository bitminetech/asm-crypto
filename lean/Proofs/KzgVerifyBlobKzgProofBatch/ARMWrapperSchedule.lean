import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnPair
import Proofs.KzgVerifyBlobKzgProof.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 96000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

def code (ctx : Context) (_ : Unit) := Calls.program ctx.profile ctx.base

theorem wrapper {ctx : Context} {s t : State} {e : Events}
    (run : LinkedExecution (code ctx) s e t) (g : ScopedPermissions ctx.parent s.mem) :
    ScopedPermissions ctx.parent t.mem ∧
    (∀ a ∈ e, Crypto.Baseline.CallAccess ctx.parent (observedAccessEvent a)) ∧
    ∀ (env : BorrowEnvironment ctx.parent (fun _ => True)) (fp : BitVec 32) (tick : Nat) (x : State),
    CPUProjection s = CPUProjection x → SameCellsOn ctx.parent.protected s.mem x.mem →
    ∃ y, FramedSchedule (code ctx) env modelStep (modelEnvironment env) tick ⟨x,fp⟩ e ⟨y,fp⟩ ∧
      CPUProjection t = CPUProjection y ∧ SameCellsOn ctx.parent.protected t.mem y.mem := by
  have access := run.borrowed_accesses g
  refine ⟨g.transport run.keeps_permissions,access,?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,path,regs,cells⟩ := run.scheduled_owned env access tick x cpu mem
  exact ⟨y,lift_schedule path fp,regs,cells⟩

#print axioms wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
