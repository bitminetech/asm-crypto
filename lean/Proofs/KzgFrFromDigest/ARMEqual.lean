import Proofs.KzgFrFromDigest.ARMResult
import Proofs.KzgFrFromDigest.ARMTrace

namespace Crypto.Kzg.FrFromDigest.ARM64

open Arm64 (State)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem output_from_cells {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    readLimbs m (outputRegion c.cpu).base = readLimbs n (outputRegion c.cpu).base := by
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply cells
    exact .inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputValid _ (by change off + i.val < 32; have := i.isLt; omega)))
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

private theorem transport_result {base : Word} {c : Invocation base} {serial actual : State}
    (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨(reg _).trans result.success, ?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← output_from_cells cells]
    exact result.bytes
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (path : Path c a b d) :
    (a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d).length ≤ 247 := by
  simp only [List.length_append, List.length_singleton, path.entry.event_count,
    path.multiply.event_count, path.tail.event_count]
  rw [Crypto.Kzg.FrMul.ARM64.verified_code.1]
  decide +kernel

private noncomputable def borrowedCPU {base : Word} (c : Invocation base) : State :=
  {c.cpu with mem := restrictMem (scope base c.cpu) c.cpu.mem}

set_option maxRecDepth 32768 in
private noncomputable def borrowedCall {base : Word} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    image := by
      apply code_view c.image
      intro i hi
      have n : (codeImage base).code.length = 112 := by change (codeImage 0).code.length = 112; decide +kernel
      rw [n] at hi
      exact .inl (.inl (caller_region_contains_offset _ c.codeValid i hi))
    multiplyImage := by
      apply code_view c.multiplyImage
      intro i hi
      have n : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).code.length = 876 := by
        simp only [Crypto.Kzg.FrMul.ARM64.program, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel
      rw [n] at hi
      exact .inl (.inr (.inl (caller_region_contains_offset _ c.multiplyValid i hi)))
    readInput := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr (.inr h))))) (c.readInput p h)
    readRadix := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr (.inl h))))) (c.readRadix p h)
    readConstants := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inl h)))) (c.readConstants p h)
    readStack := fun p h => restrict_byte_read (sc := scope base c.cpu) (.inr (.inl h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (sc := scope base c.cpu) (.inl h) (c.writeStack p h)
    writeOutput := fun p h => restrict_byte_write (sc := scope base c.cpu) (.inr h) (c.writeOutput p h)
    radixMatch := by simpa only [borrowedCPU, readLimbs, restricted_read64] using c.radixMatch
    constantsMatch := by simpa only [borrowedCPU, readLimbs, restricted_read64] using c.constantsMatch
    inverseMatch := (restricted_read64 _ _ _).trans c.inverseMatch }

private theorem borrowed_public {base : Word} (c : Invocation base) : SamePublic c (borrowedCall c) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem serial_path {base : Word} (c : Invocation base) :
    ∃ a b d, Path c a b d ∧ Result c (finished c.cpu) := by
  have ready := call_ready c
  obtain ⟨output, memory, value, pc, live, success⟩ := ready.multiply
  have frame := return_frame ready output memory
  obtain ⟨a, b, d, path⟩ := actual_path c ready pc live frame
  exact ⟨a, b, d, path, serial_result ready output memory value live success frame⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let events := a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 247 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨a, b, d, path, result⟩ := serial_path c
  obtain ⟨_, _, _, view, _⟩ := serial_path (borrowedCall c)
  have allowed : ∀ e ∈ a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d,
      CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    rw [public_trace (borrowed_public c) path view]
    have limits := restricted_scope (scope base c.cpu) c.cpu.mem
    exact view.linked.borrowed_accesses ⟨limits.read, limits.exec, limits.write⟩
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled_owned env allowed 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, a, b, d, path, scheduled, trace_bound path, transport_result cpu cells result, allowed⟩

def PinnedNativeResult {base : Word} (c : Invocation base) (out : State) : Prop :=
  Result c out ∧ PinnedResult (digestAt c.cpu.mem (c.cpu.readReg64 .x0)) (out.readReg64 .x0)
    (encode (readLimbs out.mem (outputRegion c.cpu).base))

theorem result_refines_pinned {base : Word} {c : Invocation base} {out : State}
    (result : Result c out) : PinnedNativeResult c out := by
  refine ⟨result, ?_⟩
  rw [result.success, result.bytes]
  exact pinned_result _

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := PinnedNativeResult
  stepBound := fun _ => 247
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_fr_from_digest

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result_refines_pinned result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    have sameEvents := public_trace same left right
    rw [← sameEvents] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_from_digest
end Crypto.Kzg.FrFromDigest.ARM64
