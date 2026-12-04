import Proofs.BlsG1Neg.RISCV64Result

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open LeanRV64D

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

theorem Executed.allowed {base : Addr} {c : Invocation base} {early a b d late : List (List Access)}
    (run : Executed c early a b d late) :
    ∀ e ∈ early ++ ((a ++ b) ++ d) ++ late, ∀ access ∈ e,
      CallAccess (scope base c.cpu) (memoryEvent access) := by
  intro e he access ha
  rcases List.mem_append.mp he with initial | final
  · rcases List.mem_append.mp initial with initialPart | middle
    · exact run.path.setup.borrowed_accesses c.permissions e initialPart access ha
    · have can := scoped_after run.path.setup c.permissions
      exact run.path.field.borrowed_accesses can e middle access ha
  · have can := scoped_after run.path.field (scoped_after run.path.setup c.permissions)
    exact run.path.finish.borrowed_accesses can e final access ha
where
  scoped_after {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {code : List Op}
      {seen : List (List Access)} {scope : BorrowScope} (path : Replay bytes base s code seen t)
      (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
      Crypto.HMACSHA256.RISCV64.ScopedPermissions scope t.mem := by
    induction path with
    | nil => exact permissions
    | step _ _ _ ih => exact ih (permissions.preserved (Op.permissions _ _))

theorem Executed.bound {base : Addr} {c : Invocation base} {early a b d late : List (List Access)}
    (run : Executed c early a b d late) :
    (early ++ ((a ++ b) ++ d) ++ late).length ≤ 180 := by
  simp only [List.length_append, run.path.setup.event_count, run.path.finish.event_count,
    run.callee.first.event_count, run.callee.locatePool.event_count, run.callee.finish.event_count]
  decide +kernel

theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out early a b d late, Executed c early a b d late ∧
      let events := early ++ ((a ++ b) ++ d) ++ late
      SailExecution c env events out ∧ events.length ≤ 180 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  let ready := ready_call c
  let returned := callee_returned c ready
  obtain ⟨early, a, b, d, late, native⟩ := native_path c ready returned (epilogue_grants c returned)
  have allowed := native.allowed
  obtain ⟨came, returnedCPU, finished, setup, field, finish, agrees⟩ :=
    native.path.scheduled env.schedule 0 ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun e he a ha => within_scope (allowed e he a ha)) (fun i hi => c.wrapper_held i (by omega))
      (fun i hi => c.callee_held i (by omega))
  have wrapper : ScheduledCode env.schedule riscvInstructions base c.cpu :=
    ⟨c.wrapperLoaded, env.wrapperPlacement, fun i hi => c.wrapper_held i (by omega), env.wrapperExecutable⟩
  have callee : ScheduledCode env.schedule fpCode (calleeBase base) c.cpu :=
    ⟨c.calleeLoaded, env.calleePlacement, fun i hi => c.callee_held i (by omega), env.calleeExecutable⟩
  obtain ⟨actual, machine, view, platform⟩ :=
    linked_to_sail setup field finish wrapper callee (fun e he a ha kind =>
      data_window_of_scope (allowed e he a ha) env.ram kind) env.board env.entry
  exact ⟨(finished, actual), early, a, b, d, late, native, ⟨machine, view, platform⟩, native.bound,
    transport_result agrees (native_result c returned), allowed⟩

end Crypto.BlsG1Neg.RISCV64
