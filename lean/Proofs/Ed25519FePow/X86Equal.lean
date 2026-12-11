import Proofs.Ed25519FePow.X86FreshAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

private theorem scheduled_public {base : Val} {c d : Call base} (same : SameCallerPublic c d)
    (envC : c.Environment) (envD : d.Environment) :
    ∃ outC outD events, LinkedSchedule base c.auth envC 0 c.cpu events outC ∧
      LinkedSchedule base d.auth envD 0 d.cpu events outD := by
  obtain ⟨events, _, a, b⟩ := serial_paired same
  obtain ⟨_, sa, _⟩ := schedule_path c envC a
  obtain ⟨_, sb, _⟩ := schedule_path d envD b
  exact ⟨_, _, events, sa, sb⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ScheduledResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule base c.auth env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule base c.auth env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SameCallerPublic

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := ambient_result c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := scheduled_public same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end ed25519_fe_pow

end Crypto.Ed25519.FePow.X86_64