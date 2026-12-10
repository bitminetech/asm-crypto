import Proofs.BlsFpCanonical.ARMStandardEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFpCanonical.ARM64.StandardCall
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells ScopedPermissions)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable def Invocation.clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by rfl
  refine { cpu := view sc c.cpu, live := by simpa using c.live, pc := by simpa using c.pc,
           image := ?_, multiplyImage := ?_, stackAligned := ?_, savedAligned := ?_, localAligned := ?_,
           leafAligned := ?_, returnAligned := ?_, inputAligned := ?_, outputAligned := ?_, constantAligned := c.constantAligned,
           codeValid := c.codeValid, stackValid := ?_, inputValid := ?_, outputValid := ?_,
           multiplyValid := c.multiplyValid, constantsValid := c.constantsValid,
           stackInput := ?_, stackOutput := ?_, stackCode := ?_, stackMultiply := ?_, stackConstants := ?_,
           outputCode := ?_, outputMultiply := ?_, outputConstants := ?_, readInput := ?_, readConstants := ?_,
           readStack := ?_, writeStack := ?_, writeOutput := ?_, disjoint := ?_, inputCanonical := ?_,
           constantsMatch := ?_, inverseMatch := ?_ }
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
  · simpa [locals] using c.localAligned
  · simpa [stackEq] using c.leafAligned
  · simpa using c.returnAligned
  · simpa [inputEq] using c.inputAligned
  · simpa [outputEq] using c.outputAligned
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [stackEq] using c.stackCode
  · simpa [stackEq] using c.stackMultiply
  · simpa [stackEq] using c.stackConstants
  · simpa [outputEq] using c.outputCode
  · simpa [outputEq] using c.outputMultiply
  · simpa [outputEq] using c.outputConstants
  · intro p hp
    rw [inputEq] at hp
    rw [view_mem]
    exact restrict_byte_read (Or.inl (Or.inr (Or.inr (Or.inr ⟨hp, fun h => c.disjoint p ⟨h, hp⟩⟩)))) (c.readInput p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (Or.inl (Or.inr (Or.inr (Or.inl hp)))) (c.readConstants p hp)
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_read (Or.inr (Or.inl hp)) (c.readStack p hp)
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_write (Or.inl hp) (c.writeStack p hp)
  · intro p hp
    rw [outputEq] at hp
    rw [view_mem]
    exact restrict_byte_write (Or.inr hp) (c.writeOutput p hp)
  · simpa [outputEq, inputEq] using c.disjoint
  · simpa [inputEq, readWords, view, restricted_read64] using c.inputCanonical
  · simpa [readWords, view, restricted_read64] using c.constantsMatch
  · simpa [view, restricted_read64] using c.inverseMatch

theorem Invocation.clipped_permissions {base : Word} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using
    (view_scoped (scope base c.cpu) c.cpu.mem)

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

namespace Ambient

theorem path_exists {base : Word} (c : Invocation base) : ∃ a b d, Path c a b d := by
  have ready := call_ready c
  obtain ⟨output, memory, value, pc, childSP, live⟩ := ready.multiply
  have frame := return_frame ready output memory childSP
  exact actual_path c ready pc live frame

theorem run_call {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (scope base c.cpu) (fun _ => True)) :
    ∃ out a b d, Path c a b d ∧
      let events := a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 479 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have ready := call_ready c
  obtain ⟨output, memory, value, pc, childSP, live⟩ := ready.multiply
  have frame := return_frame ready output memory childSP
  obtain ⟨a, b, d, path⟩ := actual_path c ready pc live frame
  obtain ⟨aa, bb, dd, small⟩ := path_exists c.clipped
  have same : SamePublic c.clipped c := by
    simp [SamePublic, Invocation.clipped, inputRegion, outputRegion]
  have trace := public_trace same small path
  have held := small.linked.borrowed_accesses c.clipped_permissions
  rw [trace] at held
  have owned : ∀ e ∈ a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d,
      CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using held
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, a, b, d, path, scheduled, trace_bound path,
    transport_result cpu cells (serial_result ready output memory value live frame), owned⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := fun c => BorrowEnvironment (scope _ c.cpu) (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c
  stepBound := fun _ => 479
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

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
end Ambient
end Crypto.BlsFpCanonical.ARM64.StandardCall
