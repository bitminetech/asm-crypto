import Proofs.SHA512Blocks.X86OrdinaryResult
import Proofs.SHA512Blocks.X86OrdinaryCallTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun call => 10008 * (call.message.bytes.size / 128) + 25000
  scheduled := fun {base} call env events out => LinkedSchedule base call.granted env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule base call.granted env 0 call.cpu events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨events, trace, _, count⟩ := ordinaryCallMatched call.entry call.entry rfl rfl rfl rfl rfl
  obtain ⟨out, run, result⟩ := ordinaryLiftNative call env trace (ordinarySerialResult call trace)
  exact ⟨out, events, run, count, result, fun e found access member =>
    (List.mem_singleton.mp member).symm ▸ trace.borrowed call.scoped e found⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, _⟩ := ordinaryCallMatched a.entry b.entry
    same.stack same.descriptor same.output same.offset same.length
  obtain ⟨outA, runA, _⟩ := ordinaryLiftNative a envA traceA (ordinarySerialResult a traceA)
  obtain ⟨outB, runB, _⟩ := ordinaryLiftNative b envB traceB (ordinarySerialResult b traceB)
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512

end Crypto.SHA512Blocks.X86_64.Caller
