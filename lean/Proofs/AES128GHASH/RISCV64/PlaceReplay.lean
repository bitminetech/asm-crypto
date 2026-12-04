import Proofs.AES128GHASH.RISCV64.LinkedReplay
import Proofs.AES128GHASH.RISCV64.CallBridge

namespace AES128GHASH.RV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)

private theorem placed_after {base : Addr} {s : CPU}
    (placed : ChunkCodePlacement imageBytes base s.mem) (op : GhashOp) :
    ChunkCodePlacement imageBytes base (op.step s).mem := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
    (·.x) base (byteLength imageBytes + 2)
  exact ⟨placed.window, by simpa only [Arm64.Memory.canExec, same] using placed.executable,
    placed.packed⟩

theorem Replay.placed {base : Addr} {start out : CPU} {scope : BorrowScope}
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base start ops events out)
    (initial : loaded base start) (grants : CodeGrants imageBytes base start)
    (placement : ChunkCodePlacement imageBytes base start.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (borrows : ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (Crypto.RISCV64.memoryEvent a)) :
    PlacedPath base start ops events out := by
  induction path with
  | nil => exact .nil _
  | step fetched allowed later ih =>
    apply placed_step_of_fetch initial placement fetched allowed ram
    · intro a present
      exact borrows _ (List.mem_cons_self ..) a present
    · exact ih (code_loaded_after initial grants allowed) (code_grants_after grants _)
        (placed_after placement _) (fun step seen => borrows step (List.mem_cons_of_mem _ seen))

/-- A borrowed, linked replay entails the same full-call result on Sail. -/
theorem sail_call_of_replay {base : Addr} (call : Invocation base)
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base call.cpu ops events (runCall call.cpu))
    (borrows : ∀ step ∈ events, ∀ a ∈ step,
      CallAccess (callScope base call.cpu) (Crypto.RISCV64.memoryEvent a)) :
    ∃ final, NativeRegisterPath call.machine call.cpu ops events final (runCall call.cpu) ∧
      Result call (runCall call.cpu) final :=
  sail_call_of_placed_path call (path.placed call.code call.executable call.fetch call.addresses borrows)

#print axioms sail_call_of_replay
end AES128GHASH.RV64
