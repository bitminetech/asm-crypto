import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationReverse

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 40000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline (BorrowScope Address)
open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary serial)
open Crypto.KzgBitReversal.ARM64 (FramedExecution reversal_result)
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {base : Address} {s t : State} {e f : List InstructionObservation}

theorem serialPrefix {a : Call base} {fp : BitVec 32} {inner}
    (h : Scheduled a ⟨stationary _,fp⟩ inner e t) (live : t.status = .Running) :
    LinkedExecution (imageAt base) a.cpu e t := by
  cases h with
  | phases first root wrap bit third launch path _ =>
    have fft := embed (base := base) Code.transform (fun _ => rfl) (serial path.path live)
    have args := serial third.run fft.first_running
    have reverse := reverseSerial bit.admission.call bit.admission.cpu bit.observations
      (fun _ _ => rfl) bit.scheduled
    have enter := serial wrap.run reverse.first_running
    have roots := serial root.scheduled enter.first_running
    have begin := serial first.scheduled roots.first_running
    exact ((((begin.append roots).append enter).append reverse).append args).append fft

theorem serialInterpolation {a : FullCall base} {fp : BitVec 32}
    (run : Native a ⟨stationary _,fp⟩ e t) :
    LinkedExecution (imageAt base) a.cpu e t := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  have last := serial r.last.scheduled r.last.live
  have shift := embed (base := base) Code.shift (fun _ => rfl) (serial r.shift.path last.first_running)
  have second := serial r.second.path shift.first_running
  have inverse := embed (base := base) Code.invert (fun _ => rfl) (serial r.inverse.path second.first_running)
  have first := serial r.first.path inverse.first_running
  have start := serialPrefix r.early first.first_running
  exact ((((start.append first).append inverse).append second).append shift).append last

#print axioms serialPrefix
#print axioms serialInterpolation
end Crypto.Kzg.Interpolate.ARM64
