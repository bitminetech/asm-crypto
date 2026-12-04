import Proofs.AES128GHASH.RISCV64.PlaceReplay
import Proofs.AES128GHASH.RISCV64.ScheduledReplay
import Proofs.AES128GHASH.RISCV64.CallPublic

namespace AES128GHASH.RV64

open Crypto.Baseline (BorrowScope CallAccess EnvironmentAccess AccessEvent DataRace)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.Keccak256 (byteLength)

theorem Replay.borrowed_accesses {base : Addr} {s out : CPU} {scope : BorrowScope}
    {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events out) (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s out op ops events _ allowed _ ih =>
    intro step observed a member
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a member)
    · exact ih (authority.preserved (op.permissions s)) step later a member

theorem Replay.race_free {base : Addr} {s out : CPU} {scope : BorrowScope}
    {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events out) (authority : ScopedPermissions scope s.mem)
    (event : AccessEvent) (within : EnvironmentAccess scope event) :
    ∀ step ∈ events, ∀ a ∈ step, ¬ DataRace (memoryEvent a) event := by
  intro step present a observed
  exact Crypto.Baseline.borrow_accesses_race_free _ _ _
    (run.borrowed_accesses authority step present a observed) within

theorem Invocation.image_borrowed {base : Addr} (call : Invocation base) :
    ∀ j < byteLength imageBytes, (callScope base call.cpu).protected (base + BitVec.ofNat 64 j) := by
  intro j fit
  apply call.permissions.exec
  exact (Crypto.ARM64.Imported.allPerm_true_iff call.cpu.mem (·.x) _ _).mp call.executable.executable j fit

theorem Invocation.scheduled_call {base : Addr} (call : Invocation base)
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base call.cpu ops events (runCall call.cpu))
    (env : MemorySchedule (callScope base call.cpu).protected) :
    ∃ actual, ScheduledReplay base env 0 call.cpu ops events actual ∧
      BorrowAgreement (callScope base call.cpu).protected (runCall call.cpu) actual :=
  path.scheduled_borrowed env call.image_borrowed (path.borrowed_accesses call.permissions) 0

theorem Invocation.sail_call {base : Addr} (call : Invocation base)
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base call.cpu ops events (runCall call.cpu)) :
    ∃ final, NativeRegisterPath call.machine call.cpu ops events final (runCall call.cpu) ∧
      Result call (runCall call.cpu) final :=
  sail_call_of_replay call path (path.borrowed_accesses call.permissions)

#print axioms Invocation.sail_call
#print axioms Invocation.scheduled_call
end AES128GHASH.RV64
