import Proofs.BlsG1Neg.X86ActualResult
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def callEvent (accelerated : Bool) (s : Cpu) : Event :=
  ((prepared s).rip, callInstr accelerated, [⟨true, (prepared s).regs.get .rsp - 8#64, 8⟩])

theorem Invocation.codeHeld {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (r : Image)
    (i : Nat) (hi : i < byteLength (r.bytes accelerated)) :
    (scope accelerated base c.cpu).protected (r.address accelerated base + BitVec.ofNat 64 i) := by
  apply Or.inl
  cases r with
  | wrapper =>
    apply Or.inl
    apply caller_region_contains_offset _ c.wrapperExtent i
    have size : byteLength (image accelerated) = 328 := by cases accelerated <;> decide +kernel
    simpa only [Image.bytes, size] using hi
  | callee =>
    apply Or.inr; apply Or.inl
    apply caller_region_contains_offset _ c.childExtent i
    have size : byteLength Crypto.BlsFpNeg.StandardImage.x86Instructions = 147 := by decide +kernel
    simpa only [Image.bytes, size] using hi

private theorem path_bound {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {a b d : List Event}
    (run : Path c a b d) : (a ++ [callEvent accelerated c.cpu] ++ b ++ d).length ≤ 200 := by
  simp only [List.length_append, List.length_singleton, run.enter.event_count, run.child.event_count,
    run.finish.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem run_call {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let e := a ++ [callEvent accelerated c.cpu] ++ b ++ d
      LinkedSchedule accelerated base c.authority env 0 c.cpu e out ∧ e.length ≤ 200 ∧ Result c out ∧
        ∀ event ∈ e, CallAccess (scope accelerated base c.cpu) (ReportedAccess event.1 event.2.1 event.2.2) := by
  obtain ⟨a, b, d, native⟩ := c.nativePath
  obtain ⟨out, checked, memory⟩ := native.actual.scheduled env c.permissions c.codeHeld 0 c.cpu.mem (fun _ _ => rfl)
  exact ⟨_, a, b, d, native, checked, path_bound native, transport_result memory c.serialResult,
    native.actual.borrowed_accesses c.permissions⟩

def specification (accelerated : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation accelerated
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope accelerated base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => 200
  scheduled := fun {base} c env events out => LinkedSchedule accelerated base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule accelerated base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_g1_neg

def requirements (accelerated : Bool) : Stateless.Requirements := (specification accelerated).requirements

theorem equal (accelerated : Bool) : Stateless.Equal (requirements accelerated) := by
  refine (specification accelerated).equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call call env
    exact ⟨out, _, ran, bound, result, fun e he access seen => (List.mem_singleton.mp seen).symm ▸ allowed e he⟩
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, a, b, d, left, ranA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, a₂, b₂, d₂, right, ranB, _, _, _⟩ := run_call rhs envB
    have trace := paired lhs rhs same left right
    change a ++ [callEvent accelerated lhs.cpu] ++ b ++ d = a₂ ++ [callEvent accelerated rhs.cpu] ++ b₂ ++ d₂ at trace
    rw [← trace] at ranB
    exact ⟨outA, outB, a ++ [callEvent accelerated lhs.cpu] ++ b ++ d, _, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩

#print axioms equal
end bls_g1_neg
end Crypto.BlsG1Neg.X86Profiles
