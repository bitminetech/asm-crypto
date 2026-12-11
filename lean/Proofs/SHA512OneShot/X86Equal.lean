import Proofs.SHA512Blocks.X86OrdinaryResult
import Proofs.SHA512Blocks.X86OrdinaryCallTrace
import Proofs.SHA512OneShot.EthLibDigest

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.Reference.SHA512Digest (upstream upstream_agrees)

structure NativeResult {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  digest : ∀ i : Fin 64, out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (upstream call.message).2[i.val].toBitVec
  abi : ABI call.cpu out
  shared : ∀ p, call.scope.shared p → out.mem.read p = call.cpu.mem.read p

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
  result := NativeResult
  stepBound call := 10008 * (call.message.bytes.size / 128) + 25000
  scheduled := fun {base} call env events out => LinkedSchedule base call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule base call.authority env 0 call.cpu events out ∧ cost = events.length ∧ cost ≤ 10008 * (call.message.bytes.size / 128) + 25000
  samePublic := Invocation.PubliclyAgrees

private theorem widen_schedule {base : Val} (call : Invocation base) {env : call.env} {tick : Nat}
    {start out : Cpu} {events : List Event}
    (path : LinkedSchedule base call.granted env tick start events out) :
    LinkedSchedule base call.authority env tick start events out := by
  have h := caller_granted call.entry
  have grants : AuthorityFlows call.granted call.authority := ⟨h.1, h.2.1, h.2.2⟩
  induction path with
  | nil => exact .nil _ _
  | step routine fetch form permitted race _ next =>
      exact .step routine fetch form (grants.grants permitted) race next

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨events, trace, _, count⟩ := ordinaryCallMatched call.entry call.entry rfl rfl rfl rfl rfl
  obtain ⟨out, run, result⟩ := ordinaryLiftNative call env trace (ordinarySerialResult call trace)
  have digest : ∀ i : Fin 64, out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (upstream call.message).2[i.val].toBitVec := by
    rw [upstream_agrees]
    exact result.digest
  exact ⟨out, events, widen_schedule call run, count, ⟨digest, result.abi, result.shared⟩, fun e found access member =>
    (List.mem_singleton.mp member).symm ▸ trace.borrowed call.scoped e found⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, count⟩ := ordinaryCallMatched a.entry b.entry
    same.stack same.descriptor same.output same.offset same.length
  obtain ⟨outA, runA, _⟩ := ordinaryLiftNative a envA traceA (ordinarySerialResult a traceA)
  obtain ⟨outB, runB, _⟩ := ordinaryLiftNative b envB traceB (ordinarySerialResult b traceB)
  exact ⟨outA, outB, events, events.length, ⟨widen_schedule a runA, rfl, count⟩,
    ⟨widen_schedule b runB, rfl, same.length ▸ count⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512
end Crypto.SHA512OneShot.X86_64
