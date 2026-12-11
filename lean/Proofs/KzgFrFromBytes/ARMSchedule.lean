import Proofs.KzgFrFromBytes.ARMResult
import Proofs.KzgFrFromBytes.ARMTrace

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (State)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64 restricted_scope)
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
  refine ⟨(reg _).trans result.status, ?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · obtain source := result.bytes
    cases parsed : parse (FrFromDigest.digestAt c.cpu.mem (c.cpu.readReg64 .x0)) with
    | none =>
      try rw [parsed] at source
      exact fun p inside => (cells p (.inr (.inr inside))).symm.trans (source p inside)
    | some expected =>
      try rw [parsed] at source
      rw [← output_from_cells cells]
      exact source
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)


private noncomputable def borrowedCPU {base : Word} (c : Invocation base) : State :=
  {c.cpu with mem := restrictMem (scope base c.cpu) c.cpu.mem}

set_option maxRecDepth 32768 in
private noncomputable def borrowedCall {base : Word} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    image := by
      apply code_view c.image
      intro i hi
      have n : (codeImage base).code.length = 188 := by change (codeImage 0).code.length = 188; decide +kernel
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

private theorem borrowed_public {base : Word} (c : Invocation base) : SamePublic c (borrowedCall c) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [borrowedCall, borrowedCPU, FrFromDigest.digestAt, AES128GHASH.RV64.octets, Arm64.State.readReg64, Arm64.State.readReg, restricted_read8]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem accepting_path {base : Word} (c : Invocation base) (valid : c.valid) :
    ∃ a b d e, AcceptPath c a b d e ∧ Result c (finished c.cpu) := by
  have ready := call_ready c valid
  obtain ⟨output, memory, value, pc, live⟩ := ready.multiply
  have frame := return_frame ready output memory
  obtain ⟨a, b, d, e, path⟩ := accept_path c valid ready pc live frame
  exact ⟨a, b, d, e, path, serial_accept valid ready output memory value live frame⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_accept {base : Word} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d e, AcceptPath c a b d e ∧
      let events := a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 268 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  obtain ⟨a, b, d, e, path, result⟩ := accepting_path c valid
  have same := borrowed_public c
  have validView := (public_valid same).mp valid
  obtain ⟨_, _, _, _, view, _⟩ := accepting_path (borrowedCall c) validView
  have access : ∀ item ∈ a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e,
      CallAccess (scope base c.cpu) (observedAccessEvent item) := by
    rw [public_accept same valid validView path view]
    have limits := restricted_scope (scope base c.cpu) c.cpu.mem
    exact view.linked.borrowed_accesses ⟨limits.read, limits.exec, limits.write⟩
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  have budget : (a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e).length ≤ 268 := by
    simp only [List.length_append, List.length_singleton, path.entry.event_count, path.prepare.event_count,
      path.multiply.event_count, path.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
    decide +kernel
  exact ⟨out, a, b, d, e, path, scheduled, budget,
    transport_result cpu cells result, access⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem run_reject {base : Word} (c : Invocation base) (invalid : ¬ c.valid) (env : c.Environment) :
    ∃ out a b, RejectPath c a b ∧
      let events := a ++ b
      LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ events.length ≤ 268 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
  obtain ⟨a, b, path⟩ := reject_path c invalid
  have same := borrowed_public c
  have invalidView : ¬ (borrowedCall c).valid := fun valid => invalid ((public_valid same).mpr valid)
  obtain ⟨_, _, view⟩ := reject_path (borrowedCall c) invalidView
  have access : ∀ item ∈ a ++ b, CallAccess (scope base c.cpu) (observedAccessEvent item) := by
    rw [public_reject same invalid invalidView path view]
    have limits := restricted_scope (scope base c.cpu) c.cpu.mem
    exact view.linked.borrowed_accesses ⟨limits.read, limits.exec, limits.write⟩
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  have budget : (a ++ b).length ≤ 268 := by
    simp only [List.length_append, path.entryEvents.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨out, a, b, path, scheduled, budget, transport_result cpu cells (serial_reject c invalid),
    access⟩

end Crypto.Kzg.FrFromBytes.ARM64
