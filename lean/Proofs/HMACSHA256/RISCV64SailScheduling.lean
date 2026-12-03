import Proofs.HMACSHA256.RISCV64Scheduling
import Proofs.RISCV64.SailScheduling

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

abbrev SailReady (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) (config : Machine) :=
  CertifiedSchedule (ProgramStep base) env config

theorem SailReady.symbolic {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {config : Machine} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : SailReady base env config tick s events out) :
    ScheduledExecution base env tick s events out := by
  induction path with
  | nil tick s => exact .nil tick s
  | cons head _ _ ih | consRun head _ _ ih => exact .cons head ih

/-- Lift a certified HMAC/SHA linked schedule to the actual Sail fetch, decode
and retirement loop. The recorded events are in the same order and the final
symbolic PC, registers, and mapped memory are related to the Sail machine. -/
theorem SailReady.run {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {config : Machine} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : SailReady base env config tick s events out) {m : Machine} (configured : SystemRegistersAgree config m)
    (view : StateAgrees m s) :
    ∃ actual trace, ScheduledRun env tick m s trace actual out ∧
      trace.map Prod.snd = events ∧ StateAgrees actual out ∧ SystemRegistersAgree m actual :=
  CertifiedSchedule.run path configured view

/-- A local resolver and a SHA resolver can certify the existing scheduled
path together. Each resolver is used at the post-environment state recorded
by the scheduled transition. -/
theorem ScheduledExecution.sailReady {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (config : Machine)
    (path : ScheduledExecution base env tick s events out)
    (resolveLocal : ∀ {r : Routine} {current : CPU} {op : Op},
      r ∈ localBodies →
      r.fetch (decodeAt r) Op.width (routineAddress base r) current.pc current.mem.read8 =
        some op →
      (op.accesses current).all (Access.permitted current.mem) = true →
      ∀ m, SystemRegistersAgree config m → StateAgrees m current →
        ∃ ast, ScheduledStep m current (op.step current) ast)
    (resolveSHA : ∀ {current after : CPU} {trace : List Access} {returned : Bool},
      checkedStep (shaAddress base) current = some (after, trace, returned) →
      ∀ m, SystemRegistersAgree config m → StateAgrees m current →
        ∃ ast final, stepScalar.run m = .ok (some ast) final ∧ StateAgrees final after ∧
          SystemRegistersAgree m final) :
    SailReady base env config tick s events out := by
  induction path with
  | nil tick s => exact .nil tick s
  | cons head tail ih =>
    cases head with
    | hmac routine fetched allowed =>
      exact .cons (.hmac routine fetched allowed) (resolveLocal routine fetched allowed) ih
    | sha step =>
      exact .consRun (.sha step) (resolveSHA step) ih

end Crypto.HMACSHA256.RISCV64
