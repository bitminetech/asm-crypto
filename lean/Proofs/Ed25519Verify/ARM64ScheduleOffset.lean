import Proofs.Ed25519Sign.ARM64HashSchedule
import Proofs.Ed25519Sign.ARM64Schedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule childEnvironment)

abbrev shifted {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :=
  childEnvironment (child := scope) (fun _ hit => hit) (fun _ hit => hit) env tick

theorem Schedule.unshift {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) {step before events after}
    (run : Schedule (shifted env tick) step before events after) :
    Schedule env (tick + step) before events after := by
  induction run with
  | done => exact .done _ _
  | step allowed live fetched globals access safe _ ih =>
    exact .step allowed live fetched globals access safe (by simpa only [Nat.add_assoc] using ih)

theorem Schedule.unshift_zero {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) {before events after}
    (run : Schedule (shifted env tick) 0 before events after) :
    Schedule env tick before events after := by
  simpa only [Nat.add_zero] using Schedule.unshift env tick run

end Crypto.Ed25519.Verify.ARM64
