import Proofs.BlsG2Decode.X86Serial
import Proofs.BlsG2Uncompress.X86Schedule
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

structure Caller (adx : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  resources : ResourcesAt adx base authority cpu

variable {adx : Bool} {base : Val}

def Caller.Environment (c : Caller adx base) := Crypto.X86_64.Environment (scope adx base c.cpu)

def Executed (c : Caller adx base) (env : c.Environment) (events : List Event) (out : Cpu) :=
  Scheduled adx base c.authority env 0 c.cpu events out ∧
    ∃ serial, Serial adx base c.authority c.cpu events serial

structure CallerResult (c : Caller adx base) (out : Cpu) : Prop where
  functional : Result c.cpu out
  readonly : ∀ p, (scope adx base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

private theorem realize (c : Caller adx base) (env : c.Environment) {final : Cpu} {es : List Event}
    (joined : Joined adx base c.authority c.cpu es final) (r : Result c.cpu final) :
    ∃ out, Executed c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scope adx base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, run, held⟩ := joined.walk.schedule env 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  have output p (hit : (callerOutput c.cpu).Contains p) : m.read p = final.mem.read p :=
    held p (.inr (.inr hit))
  refine ⟨_, ⟨run, final, joined.walk.serial⟩,
    ⟨⟨⟨r.abi.stack, r.abi.returnPC, r.abi.saved, r.abi.live⟩, r.preservedPlatform, r.status, ?_, ?_⟩,
      fun p h => (held p (.inl h)).trans (joined.shared p h)⟩, joined.walk.rights⟩
  · intro point success
    exact (BlsG2Uncompress.X86_64.caller_point_agree c.cpu final m c.resources.boundary.output.valid output).trans
      (r.success point success)
  · exact fun invalid p hit => (output p hit).trans (r.rollback invalid p hit)

def specification (adx : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller adx
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope adx base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := CallerResult
  stepBound := fun _ => instructionBound adx
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

private theorem profile_equal (fast : Bool) : Stateless.Equal (specification fast).requirements := by
  refine (specification fast).equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro addr c env
    obtain ⟨es, _, _, run, _, bound, result, _⟩ :=
      paired_serial c.resources c.resources ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, valid, allowed⟩ := realize c env run result
    exact ⟨out, es, scheduled, bound, valid,
      fun e hit a member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro addr a b envA envB same profile
    obtain ⟨es, _, _, runA, runB, _, valueA, valueB⟩ := paired_serial a.resources b.resources same
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA valueA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB valueB
    exact ⟨outA, outB, es, (es.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

namespace bls_g2_decode

def requirements : Stateless.Requirements := (specification false).requirements

theorem equal : Stateless.Equal requirements := profile_equal false

#print axioms equal

end bls_g2_decode

namespace ADX.bls_g2_decode

def requirements : Stateless.Requirements := (specification true).requirements

theorem equal : Stateless.Equal requirements := profile_equal true

#print axioms equal

end ADX.bls_g2_decode
end Crypto.BlsG2Decode.X86_64
