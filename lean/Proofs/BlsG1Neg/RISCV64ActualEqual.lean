import Proofs.BlsG1Neg.RISCV64ActualPublic
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1Neg.RISCV64Actual

open Crypto.Baseline
open Crypto.RISCV64 (Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)

private noncomputable def clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine { c with
    cpu := view sc c.cpu
    wrapperLoaded := ?_
    calleeLoaded := ?_
    point := ?_
    pool := ?_
    wrapperExecutable := ?_
    fpExecutable := ?_
    readable := ?_
    writable := ?_ }
  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.wrapperLoaded i hi
  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (calleeBase base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.calleeLoaded i hi
  · simpa [pointAt, Crypto.BlsFpNeg.ARM64.readWords] using c.point
  · simpa [Crypto.BlsFpNeg.RISCV64.Standard.memoryWords] using c.pool
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (fun i hi => c.wrapper_held i hi)]
    exact c.wrapperExecutable
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (fun i hi => c.callee_held i hi)]
    exact c.fpExecutable
  · intro p hp
    change (view sc c.cpu).mem.canRead p 1 = true
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rcases hp with input | frame | pool
      · exact .inl (.inr (.inr (.inr input)))
      · exact .inr (.inr frame)
      · exact .inl (.inr (.inr (.inl pool))))]
    exact c.readable p hp
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hp)]
    exact c.writable p hp

theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out early middle late, Executed c early middle late ∧
      let events := early ++ middle ++ late
      SailExecution c env events out ∧ events.length ≤ 240 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨early, middle, late, native⟩ := native_path c
  -- The clipped replay certifies ownership. Execute the same events on the original state.
  let small := clipped c
  obtain ⟨_, _, _, privatePath⟩ := native_path small
  have same : SamePublic small c := by simp [SamePublic, small, clipped, source, destination]
  have events := same_trace privatePath native same
  have perms : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base small.cpu) small.cpu.mem := by
    change Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base c.cpu)
      (view (scope base c.cpu) c.cpu).mem
    rw [view_mem]
    exact restricted_scope _ _
  have allowed := privatePath.allowed perms
  rw [events] at allowed
  obtain ⟨came, returnedCPU, finished, setup, field, finish, agrees⟩ :=
    native.path.scheduled env.schedule 0 ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun e he a ha => within_scope (allowed e he a ha)) (fun i hi => c.wrapper_held i (by omega))
      (fun i hi => c.callee_held i (by omega))
  have wrapper : ScheduledCode env.schedule image base c.cpu :=
    ⟨c.wrapperLoaded, env.wrapperPlacement, fun i hi => c.wrapper_held i (by omega), env.wrapperExecutable⟩
  have callee : ScheduledCode env.schedule fpCode (calleeBase base) c.cpu :=
    ⟨c.calleeLoaded, env.calleePlacement, fun i hi => c.callee_held i (by omega), env.calleeExecutable⟩
  obtain ⟨actual, machine, view, platform⟩ :=
    linked_to_sail setup field finish wrapper callee (fun e he a ha kind =>
      data_window_of_scope (allowed e he a ha) env.ram kind) env.board env.entry
  exact ⟨(finished, actual), early, middle, late, native, ⟨machine, view, platform⟩, native.bound,
    transport_result agrees (native_result c), allowed⟩


def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => 240
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_g1_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, e, middle, late, _, ran, bound, result, allowed⟩ := run_call call env
    refine ⟨out, e ++ middle ++ late, ran, bound, result, ?_⟩
    intro event he access ha
    obtain ⟨native, hn, rfl⟩ := List.mem_map.mp ha
    exact allowed event he native hn
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, eA, middleA, lateA, left, runA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, eB, middleB, lateB, right, runB, _, _, _⟩ := run_call rhs envB
    have trace := same_trace left right same
    rw [← trace] at runB
    exact ⟨outA, outB, eA ++ middleA ++ lateA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_g1_neg
end Crypto.BlsG1Neg.RISCV64Actual
