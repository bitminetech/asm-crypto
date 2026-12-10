import Proofs.BlsFpFromBytes.ARMStandardResult
import Proofs.BlsFpFromBytes.ARMStandardPath
import Proofs.BlsFpFromBytes.ARMStandardTrace
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable def Invocation.clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by rfl
  refine { c with
           cpu := view sc c.cpu, live := by simpa using c.live, pc := by simpa using c.pc,
           image := ?_, multiplyImage := ?_, stackAligned := ?_, savedAligned := ?_, localAligned := ?_,
           leafAligned := ?_, returnAligned := ?_, inputAligned := ?_, outputAligned := ?_,
           stackValid := ?_, inputValid := ?_, outputValid := ?_, stackOutput := ?_, separated := ?_,
           readInput := ?_, readRadix := ?_, readConstants := ?_, readParser := ?_,
           readStack := ?_, writeStack := ?_, writeOutput := ?_,
           radixMatch := ?_, parserMatch := ?_, constantsMatch := ?_, inverseMatch := ?_ }
  · rw [view_mem]
    apply code_view c.image
    intro i hi
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeValid
    simpa [codeImage, codeRegion, Crypto.Poly1305.ARM64.routineImage] using hi
  · rw [view_mem]
    apply code_view c.multiplyImage
    intro i hi
    apply Or.inl; apply Or.inr; apply Or.inl
    apply caller_region_contains_offset _ c.multiplyValid
    simpa [multiplyRegion, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion,
      Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage] using hi
  · simpa [Arm64.State.spAligned] using c.stackAligned
  · simpa using c.savedAligned
  · simpa [Crypto.BlsFpCanonical.ARM64.locals] using c.localAligned
  · simpa [stackEq] using c.leafAligned
  · simpa using c.returnAligned
  · simpa [inputEq] using c.inputAligned
  · simpa [outputEq] using c.outputAligned
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [scope, stackEq, inputEq, outputEq] using c.separated
  · intro p hp
    rw [inputEq] at hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr hp)))))) (c.readInput p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inl hp))))) (c.readRadix p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inl hp)))) (c.readConstants p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inl hp)))))) (c.readParser p hp)
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_read (.inr (.inl hp)) (c.readStack p hp)
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_write (.inl hp) (c.writeStack p hp)
  · intro p hp
    rw [outputEq] at hp
    rw [view_mem]
    exact restrict_byte_write (.inr hp) (c.writeOutput p hp)
  · simpa [readWords, view, restricted_read64] using c.radixMatch
  · simpa [readWords, view, restricted_read64] using c.parserMatch
  · simpa [readWords, view, restricted_read64] using c.constantsMatch
  · simpa [view, restricted_read64] using c.inverseMatch

theorem Invocation.clipped_permissions {base : Word} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using
    (view_scoped (scope base c.cpu) c.cpu.mem)


private theorem clipped_public {base : Word} (c : Invocation base) : SamePublic c.clipped c := by
  simp [SamePublic, Invocation.valid, Invocation.bytes, Invocation.clipped, inputRegion, outputRegion,
    view, readWords, restricted_read64]

private theorem accepted_path {base : Word} (c : Invocation base) (valid : c.valid) :
    ∃ a b d e, AcceptPath c a b d e := by
  have ready := call_ready c valid
  obtain ⟨output, memory, value, pc, stack, live⟩ := ready.multiply valid
  exact accept_path c valid ready pc live (return_frame ready output memory stack)

def stepBound : Nat := program.length + Crypto.BlsFpMul.ARM64.code.length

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
  let ptr := (outputRegion c.cpu).base
  change Words.mk (m.read64 ptr) (m.read64 (ptr + 8#64)) (m.read64 (ptr + 16#64))
    (m.read64 (ptr + 24#64)) (m.read64 (ptr + 32#64)) (m.read64 (ptr + 40#64)) =
    Words.mk (n.read64 ptr) (n.read64 (ptr + 8#64)) (n.read64 (ptr + 16#64))
      (n.read64 (ptr + 24#64)) (n.read64 (ptr + 32#64)) (n.read64 (ptr + 40#64))
  dsimp only [ptr]
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide), limb 32 (by decide), limb 40 (by decide)]

private theorem transport_result {base : Word} {c : Invocation base} {serial actual : State}
    (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  obtain ⟨status, bytes, returns, running, abi, frame⟩ := result
  refine ⟨(reg _).trans status, ?_, (congrArg State.pc cpu).symm.trans returns,
    (congrArg State.status cpu).symm.trans running,
    ⟨?_, (congrArg State.sp cpu).symm.trans abi.stack,
      (congrArg State.vregs cpu).symm.trans abi.vectors,
      (congrArg State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (frame p held outside)⟩
  · obtain ⟨accept, reject⟩ := bytes
    constructor
    · intro accepted matched
      rw [← output_from_cells cells]
      exact accept accepted matched
    · intro invalid p inside
      exact (cells p (.inr (.inr inside))).symm.trans (reject invalid p inside)
  · funext i
    exact (reg _).trans (congrFun abi.nonvolatile i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_accept {base : Word} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d e, AcceptPath c a b d e ∧
      let events := a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  have ready := call_ready c valid
  obtain ⟨output, memory, value, pc, stack, live⟩ := ready.multiply valid
  have frame := return_frame ready output memory stack
  obtain ⟨a, b, d, e, path⟩ := accept_path c valid ready pc live frame
  have samePublic := clipped_public c
  have smallValid := (public_valid samePublic).mpr valid
  obtain ⟨_, _, _, _, small⟩ := accepted_path c.clipped smallValid
  have held := small.linked.borrowed_accesses c.clipped_permissions
  rw [public_accept samePublic smallValid valid small path] at held
  have allowed : ∀ item ∈ a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e,
      CallAccess (scope base c.cpu) (observedAccessEvent item) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using held
  obtain ⟨out, scheduled, cpu, cells⟩ :=
    path.linked.scheduled_owned env allowed 0 c.cpu rfl (fun _ _ => rfl)
  have budget : (a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e).length ≤ stepBound := by
    simp only [List.length_append, List.length_singleton, path.entry.event_count, path.prepare.event_count,
      path.multiply.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨out, a, b, d, e, path, scheduled, budget,
    transport_result cpu cells (serial_accept valid ready output memory value live frame),
    allowed⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_reject {base : Word} (c : Invocation base) (invalid : ¬ c.valid) (env : c.Environment) :
    ∃ out a b, RejectPath c a b ∧
      let events := a ++ b
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  obtain ⟨a, b, path⟩ := reject_path c invalid
  have samePublic := clipped_public c
  have smallInvalid := fun h => invalid ((public_valid samePublic).mp h)
  obtain ⟨_, _, small⟩ := reject_path c.clipped smallInvalid
  have held := small.linked.borrowed_accesses c.clipped_permissions
  rw [public_reject samePublic smallInvalid invalid small path] at held
  have allowed : ∀ item ∈ a ++ b, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using held
  obtain ⟨out, scheduled, cpu, cells⟩ :=
    path.linked.scheduled_owned env allowed 0 c.cpu rfl (fun _ _ => rfl)
  have budget : (a ++ b).length ≤ stepBound := by
    simp only [List.length_append, path.entryEvents.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨out, a, b, path, scheduled, budget, transport_result cpu cells (serial_reject c invalid),
    allowed⟩

end Crypto.BlsFpFromBytes.StandardARM64
