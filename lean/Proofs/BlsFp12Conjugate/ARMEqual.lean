import Proofs.BlsFp12Conjugate.ARMResult
import Proofs.BlsFp12Conjugate.ARMTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : (readLimbs out.mem (targetAddr c.cpu)).values = reference (readLimbs c.cpu.mem (sourceAddr c.cpu)).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : Platform c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (memory : SameCellsOn (scopeAt base c.cpu).protected m n) :
    readLimbs m (targetAddr c.cpu) = readLimbs n (targetAddr c.cpu) := by
  unfold readLimbs
  apply congrArg₂ Limbs.mk
  · rw [readFp6_common m, readFp6_common n]
    apply readFp6_agree _ _ _ (low_valid c.targetValid)
    exact fun p hit => memory p (.inr (.inl (held_low hit)))
  · rw [readFp6_common m, readFp6_common n]
    apply readFp6_agree _ _ _ (high_valid c.targetValid)
    exact fun p hit => memory p (.inr (.inl (held_high c.targetValid hit)))

set_option maxRecDepth 14000 in
private theorem transport_result {base : Word} {c : Invocation base} {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (value : Result c serial) : Result c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  refine ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans value.returns,
    (congrArg Arm64.State.sp cpu).symm.trans value.stack,
    (congrArg Arm64.State.status cpu).symm.trans value.live,
    fun i => (register _).trans (value.saved i), ?_, ?_⟩
  · rw [← output_agrees cells]
    exact value.value
  · exact ⟨(congrArg Arm64.State.vregs cpu).symm.trans value.platform.1,
      (congrArg Arm64.State.fpsr cpu).symm.trans value.platform.2.1,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans value.platform.2.2.1,
      (register .x18).trans value.platform.2.2.2⟩
  · exact fun p held outside => (cells p held).symm.trans (value.outside p held outside)

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (path : Path c a b d) : (a ++ [instructionObservation call (prepared c.cpu)] ++ b ++ d).length ≤ 232 := by
  simp only [List.length_append, List.length_singleton, path.prefixRun.event_count,
    path.calleeRun.event_count, path.suffixRun.event_count]
  decide +kernel

set_option maxRecDepth 18000 in
private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out early middle last,
      Path c early middle last ∧
      let events := early ++ [instructionObservation call (prepared c.cpu)] ++ middle ++ last
      LinkedSchedule base env 0 c.cpu events out ∧ events.length ≤ 232 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  have p := prepared_effect c
  have child := ready_callee c p
  have done := return_from_callee child
  have fin := serial_abi p child done
  have serial : Result c (complete c.cpu) :=
    ⟨serial_value p child done fin, fin.pc, fin.stack, fin.live, fin.saved,
      serial_platform c.cpu, fun addr _ outside => serial_outside p child done fin addr outside⟩
  obtain ⟨a, b, d, path⟩ := actual_path c p child done fin
  obtain ⟨out, scheduled, cpu, cells⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, a, b, d, path, scheduled, trace_bound path, transport_result cpu cells serial,
    path.linked.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 232
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp12_conjugate

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 18000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, _, _, _, _, scheduled, bound, result, accesses⟩ := run_call c env
    exact ⟨out, _, scheduled, bound, result, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ accesses e seen⟩
  · intro base a b envA envB same _
    obtain ⟨outA, early, middle, last, routeA, scheduleA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, _, _, routeB, scheduleB, _, _, _⟩ := run_call b envB
    rw [← public_trace same routeA routeB] at scheduleB
    let events := early ++ [instructionObservation call (prepared a.cpu)] ++ middle ++ last
    exact ⟨outA, outB, events, events.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.ARM64
