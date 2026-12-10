import Proofs.BlsFpCanonical.ARMStandardResult
import Proofs.BlsFpCanonical.ARMStandardTrace

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem output_from_cells {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    readWords m (outputRegion c.cpu).base = readWords n (outputRegion c.cpu).base := by
  have limb (off : Nat) (fits : off + 8 ≤ 48) :
      m.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply cells
    exact .inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputValid _ (by change off + i.val < 48; have := i.isLt; omega)))
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  have b := limb 8 (by decide)
  have c₁ := limb 16 (by decide)
  have d := limb 24 (by decide)
  have e := limb 32 (by decide)
  have f := limb 40 (by decide)
  let p := (outputRegion c.cpu).base
  change m.read64 (p + (8 : Word)) = n.read64 (p + (8 : Word)) at b
  change m.read64 (p + (16 : Word)) = n.read64 (p + (16 : Word)) at c₁
  change m.read64 (p + (24 : Word)) = n.read64 (p + (24 : Word)) at d
  change m.read64 (p + (32 : Word)) = n.read64 (p + (32 : Word)) at e
  change m.read64 (p + (40 : Word)) = n.read64 (p + (40 : Word)) at f
  unfold readWords
  rw [low, b, c₁, d, e, f]

private theorem transport_result {base : Word} {c : Invocation base} {serial actual : State}
    (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨?_, ?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← output_from_cells cells]
    exact result.bytes
  · exact (reg .x0).trans result.statusCode
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (path : Path c a b d) :
    (a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d).length ≤ 479 := by
  simp only [List.length_append, List.length_singleton, path.entry.event_count,
    path.multiply.event_count, path.tail.event_count]
  rw [Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_call {base : Word} (borrow : BorrowedInvocation base) (env : borrow.Environment) :
    let c := borrow.serial
    ∃ out a b d, Path c a b d ∧
      let events := a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 479 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let c := borrow.serial
  have ready := call_ready c
  obtain ⟨output, memory, value, pc, childSP, live⟩ := ready.multiply
  have frame := return_frame ready output memory childSP
  obtain ⟨a, b, d, path⟩ := actual_path c ready pc live frame
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled env borrow.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, a, b, d, path, scheduled, trace_bound path,
    transport_result cpu cells (serial_result ready output memory value live frame),
    path.linked.borrowed_accesses borrow.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := BorrowedInvocation
  Environment := BorrowedInvocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.serial.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.serial
  stepBound := fun _ => 479
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.serial.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.serial.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => SamePublic a.serial b.serial

namespace bls_fp_canonical_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    have sameEvents := public_trace same left right
    rw [← sameEvents] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_canonical_standard
end Crypto.BlsFpCanonical.ARM64.StandardCall
