import Proofs.BlsAggregate.ARMScheduled
import Proofs.BlsAggregate.ARMPlatform
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG1Compress.ARM64 (platform_of_view)


open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 restricted_read8)

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound a.cpu ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_,_,events,one,two,bound,ra,rb⟩ := paired_local a b same
  obtain ⟨outA,runA,valueA,_⟩ := realize a left one ra (path_platform one)
  obtain ⟨outB,runB,valueB,_⟩ := realize b right two rb (path_platform two)
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun c => instructionBound c.cpu
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_aggregate

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one result (path_platform one)
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal
#print axioms Crypto.BlsAggregate.ARM64.scheduled_pair

end bls_aggregate
end Crypto.BlsAggregate.ARM64
