import Proofs.AES128GHASH.RISCV64.Serial
import Proofs.AES128GHASH.RISCV64.PlacedPath

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr Access)
open Crypto.RISCV64.SailPort

/-- Any linked placed execution of the serial call has the independent GHASH
    result, restores the ABI state, and preserves the modeled system state. -/
theorem sail_call_of_placed_path {base : Addr} (call : Invocation base)
    {ops : List GhashOp} {events : List (List Access)}
    (path : PlacedPath base call.cpu ops events (runCall call.cpu)) :
    ∃ final, NativeRegisterPath call.machine call.cpu ops events final (runCall call.cpu) ∧
      Result call (runCall call.cpu) final := by
  obtain ⟨finish, actual, agrees, platform⟩ := path.sail call.board call.agreement
  have serial := run_call_correct call
  exact ⟨finish, actual, serial.returned, serial.stack, serial.saved, agrees, platform, serial.output, serial.frame⟩

#print axioms sail_call_of_placed_path
end AES128GHASH.RV64
