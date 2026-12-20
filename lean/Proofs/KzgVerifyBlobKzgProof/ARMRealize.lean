import Proofs.KzgVerifyBlobKzgProof.ARMLiteral
import Proofs.KzgVerifyBlobKzgProof.ARMHardware

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions acceleratedKeySHAEnvironment fetch_same_cells)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Wrapper.Follow (CapacityStep capacityOp Literal capacity_effect literalAccess sized)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {base : Address} {sc : BorrowScope} {s t u : State} {e f : List InstructionObservation}

theorem Journey.realize (h : Journey base s e t) (g : ScopedPermissions sc s.mem) :
    Realized base sc s e t := by
  induction h with
  | wrapper r => exact .scalar g (place .origin (fun _ => rfl) r)
  | point c which r => exact .scalar g (place (.point c which) (fun _ => rfl) r)
  | arrange r =>
    cases r with
    | run first literal last =>
      have head : Realized base sc _ _ _ := .scalar g (place .origin (fun _ => rfl) first)
      have mid := literal_realized literal head.perm
      have tail : Realized base sc _ _ _ := .scalar mid.perm (place .origin (fun _ => rfl) last)
      exact head.append (mid.append tail)
  | parse r =>
    cases r with
    | pass c run => exact .scalar g (place .parser (fun _ => rfl) run.path)
  | hash r => exact hash_realized g r
  | evaluate r =>
    cases r with
    | pass c run => exact .scalar g (place .evaluate (fun _ => rfl) run.run)
  | worker r => exact .scalar g (place .worker (fun _ => rfl) r.linked)
  | append _ _ first last =>
    have a := first g
    exact a.append (last a.perm)

#print axioms Journey.realize

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
