import Proofs.KzgFrCanonical.ARMResult
import Proofs.KzgFrCanonical.ARMTrace

namespace Crypto.Kzg.FrCanonical.ARM64

open Arm64 (State)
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
  refine ⟨?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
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
    (a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d).length ≤ 239 := by
  simp only [List.length_append, List.length_singleton, path.entry.event_count,
    path.multiply.event_count, path.tail.event_count]
  rw [Crypto.Kzg.FrMul.ARM64.verified_code.1]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_call {base : Word} (borrow : BorrowedInvocation base) (env : borrow.Environment) :
    let c := borrow.serial
    ∃ out a b d, Path c a b d ∧
      let events := a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 239 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let c := borrow.serial
  have ready := call_ready c
  obtain ⟨output, memory, value, pc, live⟩ := ready.multiply
  have frame := return_frame ready output memory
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
  stepBound := fun _ => 239
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.serial.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.serial.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => SamePublic a.serial b.serial

namespace kzg_fr_canonical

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

end kzg_fr_canonical
end Crypto.Kzg.FrCanonical.ARM64
