import Proofs.KzgFrFromBytes.RISCVTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult)


def stepBound : Nat := transfer.length + Crypto.Kzg.FrMul.RISCV64.program.length + (tail 0).length

private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (scope base c.cpu) c.cpu.mem)

private theorem restrict_read_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.protected p) (allowed : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true :=
  (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private theorem restrict_write_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.exclusive p) (allowed : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true :=
  (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    image := by
      intro i
      have readback : (fun p => UInt8.ofBitVec ((borrowedCPU c).mem.read8 p)) =
          (fun p => UInt8.ofBitVec (c.cpu.mem.read8 p)) := by
        funext p
        change UInt8.ofBitVec ((restrictMem (scope base c.cpu) c.cpu.mem).read8 p) = _
        rw [restricted_read8]
      unfold Crypto.Poly1305.RISCV64.loaded
      rw [readback]
      exact c.image i
    executable := fun i => (restricted_exec (c.image_held i)).trans (c.executable i)
    readInput := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr h)))) (c.readInput p h)
    readRadix := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inl h)))) (c.readRadix p h)
    readConstants := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inl h))) (c.readConstants p h)
    readStack := fun p h => restrict_read_byte (sc := scope base c.cpu) (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inr h) (c.writeStack p h)
    writeOutput := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inl h) (c.writeOutput p h)
    radix := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.radix
    constants := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.constants
    inverse := by simpa only [borrowedCPU, CPU.write, restricted_read64] using c.inverse }

private theorem borrowed_public {base : Addr} (c : Invocation base) : SamePublic c (borrowedCall c) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [borrowedCall, borrowedCPU, CPU.write, CPU.reg, FrFromDigest.digestAt, AES128GHASH.RV64.octets, restricted_read8]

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
  have same := borrowed_public c
  have validView := (public_valid same).mp valid
  have readyView := call_ready (borrowedCall c) validView
  obtain ⟨wView, returnedView⟩ := readyView.native_mul
  obtain ⟨_, _, _, view⟩ := accept_replay (borrowedCall c) validView readyView wView returnedView
  have allowed : ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
    rw [public_accept same valid validView path view]
    exact view.allowed (restricted_scope (scope base c.cpu) c.cpu.mem)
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
  have same := borrowed_public c
  have invalidView : ¬ (borrowedCall c).valid := fun valid => invalid ((public_valid same).mpr valid)
  obtain ⟨_, view⟩ := reject_replay (borrowedCall c) invalidView
  have allowed : ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
    rw [public_reject same invalid invalidView path view]
    exact view.borrowed_accesses (restricted_scope (scope base c.cpu) c.cpu.mem)
  obtain ⟨out, native, agrees⟩ := schedule_rejection c env path allowed
  have bound : events.length ≤ stepBound := by
    rw [path.event_count]
    decide +kernel
  exact ⟨out, events, path, native, bound, reject_result c invalid path agrees, allowed⟩

def PinnedNativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop :=
  Result c out ∧ PinnedResult (FrFromDigest.digestAt c.cpu.mem (c.cpu.reg 10#5))
    (out.reg 10#5) (EthLib.Base.ByteOrder.toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs out.mem (outputRegion c.cpu).base).value)
    (∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)

theorem result_refines_pinned {base : Addr} {c : Invocation base} {out : CPU}
    (result : Result c out) : PinnedNativeResult c out :=
  ⟨result, pinned_result _ _ _ _ result.status result.bytes⟩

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
  result := fun c out => PinnedNativeResult c out.1
  stepBound := fun _ => stepBound
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_fr_from_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)

  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := run_accept c valid env
      refine ⟨out, a ++ b ++ d, native, bound, result_refines_pinned result, ?_⟩
      intro e seen access member
      obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
      exact allowed e seen actual real
    · obtain ⟨out, events, _, native, bound, result, allowed⟩ := run_reject c valid env
      refine ⟨out, events, native, bound, result_refines_pinned result, ?_⟩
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

end kzg_fr_from_bytes
end Crypto.Kzg.FrFromBytes.RISCV64
