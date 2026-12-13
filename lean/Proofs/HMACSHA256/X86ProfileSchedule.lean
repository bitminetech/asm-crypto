import Proofs.HMACSHA256.X86ProfileRanges
import Proofs.HMACSHA256.X86Scheduling

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)

inductive ProfileScheduledSteps (r : Routine) (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ProfileScheduledSteps r base authority env tick s [] s
  | cons {tick : Nat} {s out : Cpu} {i : Instr} {accesses : List DataAccess} {events : List Event}
      (fetched : r.fetch (decodeAt r) Instr.len base s.rip (env.memory tick s).read = some i)
      (known : LocalInstruction i) (live : s.ms = none) (direction : s.flags.df = false)
      (reported : localAccesses s i = some accesses)
      (permitted : PermittedAccesses authority s i accesses)
      (raceFree : ¬ DataRace (ReportedAccess s.rip i accesses) (env.event tick s))
      (tail : ProfileScheduledSteps r base authority env (tick + 1)
        (step i {s with mem := env.memory tick s}) events out) :
      ProfileScheduledSteps r base authority env tick s ((s.rip, i, accesses) :: events) out

theorem ProfileRoutineSteps.borrowed_accesses {r base authority s out events}
    (run : ProfileRoutineSteps r base authority s events out) {scope : BorrowScope}
    (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | cons _ _ _ _ _ allowed _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | rest
    · exact authorized_event rights (fun p hit => (allowed.1 p hit).2)
        (fun a seen p hit => (allowed.2 a seen p hit).2)
    · exact ih e rest

theorem ProfileRoutineSteps.schedule {r base authority s out events}
    (run : ProfileRoutineSteps r base authority s events out) {scope : BorrowScope}
    (env : Environment scope) (owned : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (tick : Nat) (memory : Mem) (initial : KeepsBorrowed scope s.mem.read memory.read) :
    ∃ final, ProfileScheduledSteps r base authority env tick {s with mem := memory} events {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read := by
  induction run generalizing tick memory with
  | nil => exact ⟨memory, .nil _ _, initial⟩
  | @cons s out i accesses events fetched known live direction reported permitted tail ih =>
    let current := {s with mem := memory}
    let incoming := env.memory tick current
    have agreement := initial.trans (env.keeps tick current)
    have access := owned _ List.mem_cons_self
    have ready := profile_fetch_overlay fetched (fun p h => agreement p (access.1 _ (.inl h)))
    have values : ReadsAgree accesses s.mem incoming := fun p h => agreement p (access.1 _ (.inr h))
    obtain ⟨patch, _, memoryEffect, stepped⟩ :=
      local_memory_effect i s incoming accesses known live direction reported values
    have afterCells : KeepsBorrowed scope (step i s).mem.read (patch.apply incoming).read := by
      rw [memoryEffect]
      exact patch.keeps agreement
    obtain ⟨final, remained, same⟩ := ih (fun e he => owned e (List.mem_cons_of_mem _ he)) (tick + 1)
      (patch.apply incoming) afterCells
    have raceFree := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    have run : ProfileScheduledSteps r base authority env (tick + 1)
        (step i {current with mem := incoming}) events {out with mem := final} := by
      change ProfileScheduledSteps r base authority env (tick + 1) (step i {s with mem := incoming}) events _
      rw [stepped]
      exact remained
    exact ⟨final, .cons ready known live direction (by simpa only [localAccesses_overlay] using reported)
      permitted raceFree run, same⟩

end Crypto.HMACSHA256.X86_64
