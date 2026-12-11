import Proofs.BlsG2Neg.X86Result
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (replay_observes)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def callEvent (s : Cpu) : Event := ((prepared s).rip, call, [⟨true, (prepared s).regs.get .rsp - 8#64, 8⟩])

private theorem path_bound {base : Val} {c : Invocation base} {a b d : List Event}
    (run : Path c a b d) : (a ++ [callEvent c.cpu] ++ b ++ d).length ≤ 217 := by
  obtain ⟨trace, field, rfl⟩ := run.field
  simp only [List.length_append, List.length_singleton, run.enter.event_count, field.count,
    run.finish.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let e := a ++ [callEvent c.cpu] ++ b ++ d
      LinkedSchedule base c.authority env 0 c.cpu e out ∧ e.length ≤ 217 ∧ Result c out ∧
        ∀ event ∈ e, CallAccess (scope base c.cpu) (ReportedAccess event.1 event.2.1 event.2.2) := by
  have initial := prepare_call c
  have ready := ready_call c initial
  have negated := fp2_returned c ready
  have final := finish c initial ready negated
  obtain ⟨a, b, d, native⟩ := native_path c initial ready negated final
  obtain ⟨out, checked, memory⟩ := native.actual.scheduled env c.permissions c.codeHeld 0 c.cpu.mem (fun _ _ => rfl)
  have result := native_result c initial ready negated final native.actual.keeps_platform
  exact ⟨_, a, b, d, native, checked, path_bound native, transport_result memory result,
    native.actual.borrowed_accesses c.permissions⟩

def SamePublic {base : Val} (lhs rhs : Invocation base) : Prop :=
  source lhs.cpu = source rhs.cpu ∧ destination lhs.cpu = destination rhs.cpu ∧
    stack lhs.cpu = stack rhs.cpu ∧ lhs.cpu.mem.readSize .q (stack lhs.cpu) = rhs.cpu.mem.readSize .q (stack rhs.cpu)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem trace_public {base : Val} {lhs rhs : Invocation base} {a₀ b₀ d₀ a₁ b₁ d₁ : List Event}
    (left : Path lhs a₀ b₀ d₀) (right : Path rhs a₁ b₁ d₁) (same : SamePublic lhs rhs) :
    a₀ ++ [callEvent lhs.cpu] ++ b₀ ++ d₀ = a₁ ++ [callEvent rhs.cpu] ++ b₁ ++ d₁ := by
  obtain ⟨src, dst, stackSame, _⟩ := same
  have enter : a₀ = a₁ := by
    rw [replay_observes left.enter, replay_observes right.enter, prefix_events _ lhs.live, prefix_events _ rhs.live,
      lhs.pc, rhs.pc, src, dst, stackSame]
  have p := prepare_call lhs
  have p' := prepare_call rhs
  have edge : callEvent lhs.cpu = callEvent rhs.cpu := by
    rw [callEvent, callEvent, p.pc, p'.pc, p.stack, p'.stack, stackSame]
  have ready := ready_call lhs p
  have ready' := ready_call rhs p'
  obtain ⟨leftTrace, leftRoutes, rfl⟩ := left.field
  obtain ⟨rightTrace, rightRoutes, rfl⟩ := right.field
  have sameAddress : Crypto.BlsFp2NegStandard.X86_64.SamePublic (called lhs.cpu) (called rhs.cpu) := by
    refine ⟨ready.pc.trans ready'.pc.symm, ?_, ?_, ?_, ?_⟩
    · rw [ready.stack, ready'.stack, stackSame]
    · change (called lhs.cpu).regs.get .rsi = (called rhs.cpu).regs.get .rsi
      rw [ready.destination, ready'.destination, dst]
    · change (called lhs.cpu).regs.get .rdi = (called rhs.cpu).regs.get .rdi
      rw [ready.source, ready'.source, src]
    · change (called lhs.cpu).mem.readSize .q ((called lhs.cpu).regs.get .rsp) =
        (called rhs.cpu).mem.readSize .q ((called rhs.cpu).regs.get .rsp)
      exact ready.link.trans ready'.link.symm
  have body := Crypto.BlsFp2NegStandard.X86_64.public_trace leftRoutes rightRoutes ready.boundary ready'.boundary sameAddress
  have r := fp2_returned lhs ready
  have r' := fp2_returned rhs ready'
  have tail : d₀ = d₁ := by
    rw [replay_observes left.finish, replay_observes right.finish, exit_events _ r.live, exit_events _ r'.live,
      r.pc, r'.pc, r.stack, r'.stack, stackSame]
  rw [enter, edge, body, tail]

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => 217
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_g2_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call call env
    exact ⟨out, _, ran, bound, result, fun e he access seen => (List.mem_singleton.mp seen).symm ▸ allowed e he⟩
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, a, b, d, left, ranA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, _, _, _, right, ranB, _, _, _⟩ := run_call rhs envB
    have trace := trace_public left right same
    rw [← trace] at ranB
    exact ⟨outA, outB, a ++ [callEvent lhs.cpu] ++ b ++ d, _, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩

#print axioms equal

end bls_g2_neg
end Crypto.BlsG2Neg.X86_64
