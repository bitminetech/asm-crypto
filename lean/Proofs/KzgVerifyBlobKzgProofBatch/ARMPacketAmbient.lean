import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSerial

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.ARM64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)




open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)

theorem linked {base : Address} {s t : State} {e : Events}
    (path : LinkedExecution base s e t) :
    Crypto.ARM64.Linked.LinkedExecution (linkedImage base) s e t := by
  induction path with
  | nil s live => exact .nil s live
  | step admitted live site fetched _ ih =>
    cases admitted with
    | localStep allowed => exact .step (.localStep allowed) live site fetched ih
    | call offset => exact .step (.call offset) live site fetched ih

abbrev FullPath (base : Address) := Crypto.ARM64.Linked.LinkedExecution (linkedImage base)
#print axioms linked

structure Resumed {base : Address} (c : AmbientInvocation base) (t : State) : Prop where
  result : Crypto.BlsG2Neg.ARM64.Result (clipped c) (view (scope base c.cpu) t)
  outside : ∀ q, ¬(pointRegion (outputAddress c.cpu)).Contains q → ¬(frameRegion c.cpu).Contains q →
    t.mem.cells q = c.cpu.mem.cells q

variable {base : Address} {c : AmbientInvocation base} {e : Events} {t : State}

theorem Resumed.negation (h : Resumed c t) :
    BlsG2Neg.EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu))
      (pointAt t.mem (outputAddress c.cpu)) := by
  simpa only [clipped,inputAddress,outputAddress,Crypto.BlsFp12Mul.ARM64.view_reg,pointAt_view] using h.result.ethlib

theorem restore (c : AmbientInvocation base) :
    ∃ e t, Serial (clipped c) e ∧ Resumed c t ∧ FullPath base c.cpu e t := by
  obtain ⟨e,serial,frame⟩ := execute (clipped c)
  cases serial with
  | mk h =>
    obtain ⟨t,actual,projected,kept⟩ :=
      restore_linked_path (scope := scope base c.cpu) (linked h.linked) c.cpu rfl
    refine ⟨_,t,.mk h,⟨?_,?_⟩,actual⟩
    · rw [← projected]
      exact frame.result
    · exact fun q outside away => kept q (fun hit => hit.elim outside away)

#print axioms Resumed.negation
#print axioms restore
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
