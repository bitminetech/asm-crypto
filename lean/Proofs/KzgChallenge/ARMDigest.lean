import Proofs.KzgChallenge.ARMDigestView

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.ARM64.Digest

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8)
open Crypto.Kzg.FrFromDigest.ARM64 (Word imageAt scope Invocation Result Path encode outputRegion)
open Crypto.Kzg.FrFromDigest.ARM64 (entered call call_ready return_frame actual_path serial_result)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)

structure Execution {base : Word} {s : State} (h : Passing base s)
    (events : List InstructionObservation) (out : State) : Prop where
  path : LinkedExecution (imageAt base) s events out
  bounded : events.length ≤ 247
  trace : ∃ a b d, Path (projected h) a b d ∧
    events = a ++ [instructionObservation call (entered (projected h).cpu)] ++ b ++ d
  result : Result (projected h) (view (scope base s) out)
  frame : ∀ p, ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem execute {base : Word} {s : State} (h : Passing base s) :
    ∃ events out, Execution h events out := by
  let c := projected h
  have ready := call_ready c
  obtain ⟨output, memory, agrees, pc, live, success⟩ := ready.multiply
  have frame := return_frame ready output memory
  obtain ⟨a, b, d, path⟩ := actual_path c ready pc live frame
  have bounded : (a ++ [instructionObservation call (entered c.cpu)] ++ b ++ d).length ≤ 247 := by
    simp only [List.length_append, List.length_singleton, path.entry.event_count,
      path.multiply.event_count, path.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
    decide +kernel
  obtain ⟨out, ran, exactView, unchanged⟩ := restore_linked_path (scope := scope base s) path.linked s rfl
  exact ⟨_, out, ran, bounded, ⟨a, b, d, path, rfl⟩,
    exactView ▸ serial_result ready output memory agrees live success frame, unchanged⟩

theorem result_bytes {base : Word} {s out : State} {events : List InstructionObservation}
    {h : Passing base s} (run : Execution h events out) :
    encode (readLimbs out.mem (outputRegion s).base) = referenceBytes (digestAt s.mem (s.readReg64 .x0)) := by
  have result := run.result.bytes
  change encode (readLimbs (restrictMem (scope base s) out.mem) (outputRegion s).base) =
    referenceBytes (digestAt (restrictMem (scope base s) s.mem) (s.readReg64 .x0)) at result
  rw [readLimbs_view] at result
  simpa only [digestAt, _root_.AES128GHASH.RV64.octets, restricted_read8] using result

theorem result_control {base : Word} {s out : State} {events : List InstructionObservation}
    {h : Passing base s} (run : Execution h events out) :
    out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out :=
  ⟨run.result.returns, run.result.running,
    ⟨run.result.abi.nonvolatile, run.result.abi.stack, run.result.abi.vectors,
      run.result.abi.fpsr, run.result.abi.threadPointer⟩⟩

end Crypto.Kzg.Challenge.ARM64.Digest
