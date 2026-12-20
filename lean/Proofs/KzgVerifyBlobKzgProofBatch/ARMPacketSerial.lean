import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipSite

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



inductive Serial {base : Address} (c : Invocation base) : Events → Prop where
  | mk {a b d} (path : Path c a b d) : Serial c (a ++ [Crypto.ARM64.Imported.instructionObservation call (prepared c.cpu)] ++ b ++ d)

variable {base : Address} {c g : Invocation base} {e l : Events}

theorem Serial.bound (run : Serial c e) : e.length ≤ 107 := by
  cases run with
  | mk h => exact trace_bound h

theorem Serial.same (run : Serial c e) (other : Serial g l) (same : SamePublic c g) : e = l := by
  cases run with
  | mk h =>
    cases other with
    | mk k => exact public_trace same h k

structure ReturnedFrame {base : Address} (c : Invocation base) (t : State) : Prop where
  result : Crypto.BlsG2Neg.ARM64.Result c t
  outside : ∀ q, ¬(pointRegion (outputAddress c.cpu)).Contains q → ¬(frameRegion c.cpu).Contains q →
    t.mem.cells q = c.cpu.mem.cells q

theorem execute (c : Invocation base) : ∃ e, Serial c e ∧ ReturnedFrame c (complete c.cpu) := by
  have p := prepared_call c
  have r := prepare_callee c p
  have f := fp2_returned c r
  have k := serial_frame p f
  obtain ⟨a,b,d,h⟩ := actual_path c p r f k
  refine ⟨_,.mk h,serial_result c p f k,?_⟩
  intro q outside frame
  apply serial_frame_bytes p f k
  exact fun bad => bad.elim outside frame

#print axioms Serial.bound
#print axioms Serial.same
#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
