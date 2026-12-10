import Proofs.BlsFpToBytes.ARMStandardTrace
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpToBytes.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)

open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private noncomputable def Invocation.clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by rfl
  have inputHeld (p : Word) (hp : (inputRegion c.cpu).Contains p) : sc.protected p :=
    .inl (.inr (.inr (.inr (.inr ⟨hp, fun out => c.outputInput p ⟨out, hp⟩⟩))))
  refine { c with
           cpu := view sc c.cpu, live := by simpa using c.live, pc := by simpa using c.pc,
           image := ?_, canonicalImage := ?_, multiplyImage := ?_,
           stackAligned := ?_, returnAligned := ?_, inputAligned := ?_, outputAligned := ?_,
           stackValid := ?_, inputValid := ?_, outputValid := ?_,
           stackCode := ?_, stackCanonical := ?_, stackMultiply := ?_, stackConstants := ?_,
           stackInput := ?_, stackOutput := ?_,
           outputCode := ?_, outputCanonical := ?_, outputMultiply := ?_, outputConstants := ?_,
           outputInput := ?_,
           readInput := ?_, readConstants := ?_,
           readStack := ?_, writeStack := ?_, writeOutput := ?_, inputCanonical := ?_,
           constantsMatch := ?_, inverseMatch := ?_ }
  · rw [view_mem]
    apply code_view c.image
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.codeValid i (by exact hi)))
  · rw [view_mem]
    apply code_view c.canonicalImage
    intro i hi
    exact .inl (.inr (.inl (caller_region_contains_offset _ c.canonicalValid i (by exact hi))))
  · rw [view_mem]
    apply code_view c.multiplyImage
    intro i hi
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ c.multiplyValid i (by exact hi)))))
  · simpa using c.returnAligned
  · simpa [Arm64.State.spAligned] using c.stackAligned
  · simpa [outputEq] using c.outputAligned
  · simpa [inputEq] using c.inputAligned
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq] using c.stackCode
  · simpa [stackEq] using c.stackCanonical
  · simpa [stackEq] using c.stackMultiply
  · simpa [stackEq] using c.stackConstants
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [outputEq] using c.outputCode
  · simpa [outputEq] using c.outputCanonical
  · simpa [outputEq] using c.outputMultiply
  · simpa [outputEq] using c.outputConstants
  · intro p hp
    rw [inputEq] at hp
    rw [view_mem]
    exact restrict_byte_read (inputHeld p hp) (c.readInput p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inl hp))))) (c.readConstants p hp)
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
  · simpa [inputEq, outputEq] using c.outputInput
  · simpa [inputEq, readWords, view, restricted_read64] using c.inputCanonical
  · simpa [readWords, view, restricted_read64] using c.constantsMatch
  · simpa [view, restricted_read64] using c.inverseMatch

private theorem Invocation.clipped_permissions {base : Word} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using
    (view_scoped (scope base c.cpu) c.cpu.mem)


private theorem clipped_public {base : Word} (c : Invocation base) : SamePublic c.clipped c := by
  simp [SamePublic, Invocation.clipped, inputRegion, outputRegion, view]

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
  refine ⟨?_, (reg .x0).trans result.statusCode, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← output_from_cells cells]
    exact result.bytes
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

private def events {base : Word} (c : Invocation base) (first setup mul keep encode exit : List InstructionObservation) :=
  first ++ [instructionObservation call (entered c.cpu)] ++
    (setup ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call (Crypto.BlsFpCanonical.ARM64.StandardCall.entered c.child.cpu)] ++
      mul ++ keep) ++ encode ++ exit

private def Trace {base : Word} (c : Invocation base) (seen : List InstructionObservation) : Prop :=
  ∃ first setup mul keep encode exit w, seen = events c first setup mul keep encode exit ∧
    Path c first setup mul keep encode exit ∧ Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c) ∧
    (childFinish c).mem = nestedMemory c w ∧ EncodingFacts (childFinish c) ∧ ReturnFacts c

private theorem bounded {base : Word} {c : Invocation base} {first setup mul keep encode exit : List InstructionObservation}
    (path : Path c first setup mul keep encode exit) : (events c first setup mul keep encode exit).length ≤ 520 := by
  simp only [events, List.length_append, List.length_singleton, path.entryProof.event_count,
    path.child.entry.event_count, path.child.multiply.event_count, path.child.tail.event_count, path.encoding.event_count,
    path.tail.event_count]
  rw [Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
  decide +kernel

private theorem serial_path {base : Word} (c : Invocation base) :
    ∃ seen serial, Trace c seen ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu seen serial ∧ seen.length ≤ 520 ∧
      Result c serial := by
  obtain ⟨setup, mul, keep, nested, result, w, mem⟩ := c.child_path
  have memory := c.nested_memory mem
  have encode := Invocation.encode_result result memory
  have returned := Invocation.return_facts result memory encode
  obtain ⟨first, stores, exit, path⟩ := c.native_path nested result encode returned
  exact ⟨_, _, ⟨first, setup, mul, keep, stores, exit, w, rfl, path, result, memory, encode, returned⟩,
    path.linked, bounded path, serial_result result encode returned memory⟩

private theorem public_run {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {xs ys : List InstructionObservation} (x : Trace a xs) (y : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, rfl, p, aResult, aMem, aEnc, aRet⟩ := x
  obtain ⟨_, _, _, _, _, _, _, rfl, q, bResult, bMem, bEnc, bRet⟩ := y
  exact public_trace same p q aResult bResult aMem bMem aEnc bEnc aRet bRet

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out seen, Trace c seen ∧ LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧
      seen.length ≤ 520 ∧ Result c out ∧ ∀ e ∈ seen, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨seen, serial, trace, path, bound, result⟩ := serial_path c
  obtain ⟨smallSeen, _, smallTrace, smallPath, _, _⟩ := serial_path c.clipped
  have owned := smallPath.borrowed_accesses c.clipped_permissions
  rw [public_run (clipped_public c) smallTrace trace] at owned
  have allowed : ∀ e ∈ seen, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion] using owned
  obtain ⟨out, scheduled, cpu, held⟩ := path.scheduled_owned env allowed 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, seen, trace, scheduled, bound, transport_result cpu held result, allowed⟩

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
  result := Result
  stepBound := fun _ => 520
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_to_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, seen, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, seen, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, seenA, traceA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, traceB, runB, _, _, _⟩ := run_call b envB
    rw [← public_run same traceA traceB] at runB
    exact ⟨outA, outB, seenA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_to_bytes
end Crypto.BlsFpToBytes.ARM64.StandardCall
