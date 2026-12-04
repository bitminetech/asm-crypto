import Proofs.KzgFrFromBytes.ARMResult
import Proofs.KzgFrFromBytes.ARMPath

namespace Crypto.Kzg.FrFromBytes.ARM64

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
  refine ⟨(reg _).trans result.status, ?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · obtain source := result.bytes
    cases parsed : parse (FrFromDigest.digestAt c.cpu.mem (c.cpu.readReg64 .x1)) with
    | none =>
      try rw [parsed] at source
      exact fun p inside => (cells p (.inr (.inr inside))).symm.trans (source p inside)
    | some expected =>
      try rw [parsed] at source
      rw [← output_from_cells cells]
      exact source
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_accept {base : Word} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d e, AcceptPath c a b d e ∧
      let events := a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 256 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  have ready := call_ready c valid
  obtain ⟨output, memory, value, pc, live⟩ := ready.multiply
  have frame := return_frame ready output memory
  obtain ⟨a, b, d, e, path⟩ := accept_path c valid ready pc live frame
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have budget : (a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e).length ≤ 256 := by
    simp only [List.length_append, List.length_singleton, path.entry.event_count, path.prepare.event_count,
      path.multiply.event_count, path.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
    decide +kernel
  exact ⟨out, a, b, d, e, path, scheduled, budget,
    transport_result cpu cells (serial_accept valid ready output memory value live frame),
    path.linked.borrowed_accesses c.permissions⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_reject {base : Word} (c : Invocation base) (invalid : ¬ c.valid) (env : c.Environment) :
    ∃ out a b, RejectPath c a b ∧
      let events := a ++ b
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 256 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  obtain ⟨out, a, b, path, scheduled, cpu, cells⟩ := scheduled_reject c invalid env
  have budget : (a ++ b).length ≤ 256 := by
    simp only [List.length_append, path.entryEvents.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨out, a, b, path, scheduled, budget, transport_result cpu cells (serial_reject c invalid),
    path.linked.borrowed_accesses c.permissions⟩

end Crypto.Kzg.FrFromBytes.ARM64
