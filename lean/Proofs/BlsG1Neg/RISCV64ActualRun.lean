import Proofs.BlsG1Neg.RISCV64ActualResult

namespace Crypto.BlsG1Neg.RISCV64Actual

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

theorem Executed.allowed {base : Addr} {c : Invocation base} {early middle late : List (List Access)}
    (run : Executed c early middle late)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base c.cpu) c.cpu.mem) :
    ∀ e ∈ early ++ middle ++ late, ∀ access ∈ e,
      CallAccess (scope base c.cpu) (memoryEvent access) := by
  intro e he access ha
  rcases List.mem_append.mp he with initial | final
  · rcases List.mem_append.mp initial with initialPart | middle
    · exact run.path.setup.borrowed_accesses permissions e initialPart access ha
    · have can := scoped_after run.path.setup permissions
      exact run.path.field.borrowed_accesses can e middle access ha
  · have can := scoped_after run.path.field (scoped_after run.path.setup permissions)
    exact run.path.finish.borrowed_accesses can e final access ha
where
  scoped_after {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {code : List Op}
      {seen : List (List Access)} {scope : BorrowScope} (path : Replay bytes base s code seen t)
      (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
      Crypto.HMACSHA256.RISCV64.ScopedPermissions scope t.mem := by
    induction path with
    | nil => exact permissions
    | step _ _ _ ih => exact ih (permissions.preserved (Op.permissions _ _))

theorem Executed.bound {base : Addr} {c : Invocation base} {early middle late : List (List Access)}
    (run : Executed c early middle late) :
    (early ++ middle ++ late).length ≤ 240 := by
  simp only [List.length_append, run.path.setup.event_count, run.path.finish.event_count,
    run.path.field.event_count]
  decide +kernel

end Crypto.BlsG1Neg.RISCV64Actual
