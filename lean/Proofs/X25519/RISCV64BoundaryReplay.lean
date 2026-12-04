import Proofs.X25519.RISCV64BoundaryFacts
import Proofs.X25519.RISCV64PublicAffine
import Proofs.X25519.RISCV64PublicFrame

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (TableLoaded)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)
open Crypto.Poly1305.RISCV64 (execute)

private theorem Invocation.math_entry {base : Addr} (c : Invocation base) :
    NativeImages base (fullInput c.cpu) ∧ InverseArea (fullInput c.cpu) ∧
    TableLoaded (inverseBase base) (fullInput c.cpu).mem := by
  have first := c.save_replay.append c.inputs_replayed
  exact ⟨first.images c.images, c.inverse_area.keep c.inputs_replayed c.input_stack, table_after first c.table⟩

private theorem output_access {base : Addr} (c : Invocation base) {s : CPU}
    {events : List (List Access)} (ran : NativePath base c.cpu events s)
    (ready : c.BodyReady s) : s.mem.canWrite (s.reg 18) 32 = true := by
  have raw := caller_region_write c.cpu.mem (outputRegion c.cpu) c.outputValid c.outputWrite 0 32 (by change 0 + 32 ≤ 32; decide)
  have grant : c.cpu.mem.canWrite (c.cpu.reg 12) 32 = true := by simpa [outputRegion] using raw
  have invariant := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ran.permissions (fun q => q.w && !q.x) (c.cpu.reg 12) 32
  rw [ready.output]
  simpa only [Arm64.Memory.canWrite, invariant] using grant

private theorem output_count (s : CPU) : (outputEvents s).length ≤ 10 := by
  by_cases zero : (execute computeProbe s).reg 5 = 0#64
  · simp only [outputEvents, if_pos zero, List.length_append, List.length_cons, List.length_nil, observed_count]
    decide +kernel
  · simp only [outputEvents, if_neg zero, List.length_append, List.length_cons, List.length_nil, observed_count]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem boundary_paired {base : Addr} (a b : Invocation base) (agree : a.publiclyAgrees b) :
    ∃ left right events, NativePath base a.cpu events left ∧ NativePath base b.cpu events right ∧
      NativeResult a left ∧ NativeResult b right ∧ events.length ≤ 1400000 := by
  obtain ⟨imagesA, areaA, tableA⟩ := a.math_entry
  obtain ⟨imagesB, areaB, tableB⟩ := b.math_entry
  obtain ⟨left, mathA⟩ := affine_body a.baseAligned a.loop_head a.initialized imagesA areaA tableA
  obtain ⟨right, mathB⟩ := affine_body b.baseAligned b.loop_head b.initialized imagesB areaB tableB
  have locations := Invocation.publicRegisters agree
  have enteredLocations := locations.entered
  have sp := a.input_stack.trans (enteredLocations.sp.trans b.input_stack.symm)
  obtain ⟨_, replayA, replayB, mathCount⟩ := mathA.paired mathB a.loop_head b.loop_head a.baseAligned sp
    imagesA imagesB areaA areaB tableA tableB
  have startA := a.save_replay.append (a.inputs_replayed.append replayA)
  have startB := b.save_replay.append (b.inputs_replayed.append replayB)
  have beforeA := a.body_ready mathA
  have beforeB := b.body_ready mathB
  have writeA := native_outcome beforeA.entry a.even (startA.images a.images)
    (beforeA.output.symm ▸ a.outputAligned) (output_access a startA beforeA)
  have writeB := native_outcome beforeB.entry b.even (startB.images b.images)
    (beforeB.output.symm ▸ b.outputAligned) (output_access b startB beforeB)
  have address := beforeA.output.trans (locations.destination.trans beforeB.output.symm)
  have zero : zeroProbe (outputWords left) = 0#64 ↔ zeroProbe (outputWords right) = 0#64 := by
    rw [zeroProbe_eq_zero, zeroProbe_eq_zero, beforeA.coordinate, beforeB.coordinate]
    exact agree.zero_iff
  have outputEq := outcome_events_agree (beforeA.entry.trans beforeB.entry.symm) address zero
  have returnA := a.return_replay (startA.append writeA) beforeA.after.1 beforeA.after.2
  have returnB := b.return_replay (startB.append writeB) beforeB.after.1 beforeB.after.2
  have frame := prologue_events_agree (a.pc.trans b.pc.symm) locations.sp
  have startedA : (entered a.cpu).pc = base + 56#64 := (entered_frame a.cpu).pc.trans (congrArg (· + 56#64) a.pc)
  have startedB : (entered b.cpu).pc = base + 56#64 := (entered_frame b.cpu).pc.trans (congrArg (· + 56#64) b.pc)
  have setup := input_events_agree (startedA.trans startedB.symm) enteredLocations
  have ended := return_events_agree (beforeA.after.1.trans beforeB.after.1.symm)
    (beforeA.after.2.trans (enteredLocations.sp.trans beforeB.after.2.symm))
  refine ⟨_, _, _, startA.append (writeA.append returnA), ?_, beforeA.refines, beforeB.refines, ?_⟩
  · rw [frame, setup, outputEq, ended]
    exact startB.append (writeB.append returnB)
  · simp only [List.length_append, symbolic_trace_count]
    have lengths : prologue.length + inputSetup.length + epilogue.length ≤ 200 := by decide +kernel
    have output := output_count left
    omega

end Crypto.X25519.Ladder.RISCV64
