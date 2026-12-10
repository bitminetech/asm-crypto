import Proofs.BlsFpFromBytes.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)


open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read8
  restricted_read64 restricted_read restricted_write restricted_exec)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion, view_register]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion, view_register]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by simp [stackRegion, view_register]
  have keep_read (p : Addr) (held : sc.protected p) (granted : c.cpu.mem.canRead p 1 = true) :
      (view sc c.cpu).mem.canRead p 1 = true := by
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using held)]
    exact granted
  have keep_write (p : Addr) (held : sc.exclusive p) (granted : c.cpu.mem.canWrite p 1 = true) :
      (view sc c.cpu).mem.canWrite p 1 = true := by
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using held)]
    exact granted
  refine { c with
           cpu := view sc c.cpu, pc := by simpa [view_pc] using c.pc,
           image := ?_, executable := ?_, stackAlign := ?_, returnAlign := ?_, inputAlign := ?_, outputAlign := ?_,
           stackRoom := ?_, stackValid := ?_, inputValid := ?_, outputValid := ?_,
           stackInput := ?_, outputInput := ?_, stackRadix := ?_, stackOutput := ?_, scopeSeparated := ?_,
           readInput := ?_, readRadix := ?_, readConstants := ?_, readParser := ?_,
           readStack := ?_, writeStack := ?_, writeOutput := ?_,
           radix := ?_, parser := ?_, constants := ?_, inverse := ?_ }
  · intro t i hi
    have old := c.image t i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (t.address base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact old
  · intro t
    rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact c.image_held t i hi)]
    exact c.executable t
  · simpa [view_register] using c.stackAlign
  · simpa [view_register] using c.returnAlign
  · simpa [inputEq] using c.inputAlign
  · simpa [outputEq] using c.outputAlign
  · simpa [view_register] using c.stackRoom
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [outputEq, inputEq] using c.outputInput
  · simpa [stackEq] using c.stackRadix
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [scope, inputEq, outputEq, stackEq] using c.scopeSeparated
  · intro p hp
    rw [inputEq] at hp
    exact keep_read p (.inl (.inr (.inr (.inr (.inr hp))))) (c.readInput p hp)
  · intro p hp
    exact keep_read p (.inl (.inr (.inr (.inl hp)))) (c.readRadix p hp)
  · intro p hp
    exact keep_read p (.inl (.inr (.inl hp))) (c.readConstants p hp)
  · intro p hp
    exact keep_read p (.inl (.inr (.inr (.inr (.inl hp))))) (c.readParser p hp)
  · intro p hp
    rw [stackEq] at hp
    exact keep_read p (.inr (.inr hp)) (c.readStack p hp)
  · intro p hp
    rw [stackEq] at hp
    exact keep_write p (.inr hp) (c.writeStack p hp)
  · intro p hp
    rw [outputEq] at hp
    exact keep_write p (.inl hp) (c.writeOutput p hp)
  · simpa [readLimbs, view, restricted_read64] using c.radix
  · simpa [readLimbs, view, restricted_read64] using c.parser
  · simpa [readLimbs, view, restricted_read64] using c.constants
  · simpa [view, restricted_read64] using c.inverse

theorem Invocation.clipped_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register, view_mem] using
    (restricted_scope (scope base c.cpu) c.cpu.mem)


private theorem clipped_public {base : Addr} (c : Invocation base) : SamePublic c.clipped c := by
  simp [SamePublic, Invocation.valid, Invocation.clipped, inputRegion, outputRegion, view_register, readLimbs,
    view, restricted_read64]

private theorem accepted_path {base : Addr} (c : Invocation base) (valid : c.valid) :
    ∃ a b d, Path c a b d := by
  have ready := call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  exact accept_replay c valid ready w returned

def stepBound : Nat := transfer.length + Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + (tail 0).length

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem run_accept {base : Addr} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let seen := a ++ b ++ d
      SailExecution c env seen out ∧ seen.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ seen, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  have ready := call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := accept_replay c valid ready w returned
  have samePublic := clipped_public c
  have smallValid := (public_valid samePublic).mpr valid
  obtain ⟨_, _, _, small⟩ := accepted_path c.clipped smallValid
  have held := small.allowed c.clipped_permissions
  rw [public_accept samePublic smallValid valid small path] at held
  have allowed : ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register] using held
  obtain ⟨out, native, agrees⟩ := path.scheduled env allowed
  have bound : (a ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, path.wrapper.event_count, path.inner.event_count, path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨out, a, b, d, path, native, bound, accept_result c valid ready path returned agrees, allowed⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem run_reject {base : Addr} (c : Invocation base) (invalid : ¬c.valid) (env : c.Environment) :
    ∃ out events,
      Crypto.Poly1305.RISCV64.Replay riscvInstructions base c.cpu rejectProgram events (rejection c.cpu) ∧
      SailExecution c env events out ∧ events.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨events, path⟩ := reject_replay c invalid
  have samePublic := clipped_public c
  have smallInvalid := fun h => invalid ((public_valid samePublic).mp h)
  obtain ⟨_, small⟩ := reject_replay c.clipped smallInvalid
  have held := small.borrowed_accesses c.clipped_permissions
  rw [public_reject samePublic smallInvalid invalid small path] at held
  have allowed : ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register] using held
  obtain ⟨out, native, agrees⟩ := scheduled_reject env path allowed
  have bound : events.length ≤ stepBound := by
    rw [path.event_count]
    decide +kernel
  exact ⟨out, events, path, native, bound, reject_result c invalid path agrees, allowed⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_from_bytes_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)

  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := run_accept c valid env
      refine ⟨out, a ++ b ++ d, native, bound, result, ?_⟩
      intro e seen access member
      obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
      exact allowed e seen actual real
    · obtain ⟨out, events, _, native, bound, result, allowed⟩ := run_reject c valid env
      refine ⟨out, events, native, bound, result, ?_⟩
      intro e seen access member
      obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
      exact allowed e seen actual real
  · intro base a b envA envB same profile
    by_cases hA : a.valid
    · have hB := (public_valid same).mp hA
      obtain ⟨outA, a₀, a₁, a₂, left, nativeA, _, _, _⟩ := run_accept a hA envA
      obtain ⟨outB, b₀, b₁, b₂, right, nativeB, _, _, _⟩ := run_accept b hB envB
      rw [← public_accept same hA hB left right] at nativeB
      exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
    · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
      obtain ⟨outA, eventsA, left, nativeA, _, _, _⟩ := run_reject a hA envA
      obtain ⟨outB, eventsB, right, nativeB, _, _, _⟩ := run_reject b hB envB
      rw [← public_reject same hA hB left right] at nativeB
      exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_from_bytes_standard
end Crypto.BlsFpFromBytes.StandardRISCV64
