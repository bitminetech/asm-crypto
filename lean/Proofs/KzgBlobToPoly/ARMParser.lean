import Proofs.KzgBlobToPoly.ARMParserView
import Proofs.KzgFrFromBytes.ARMSchedule
import Proofs.KzgFrFromBytes.ARMTrace

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.Kzg.FrFromBytes.ARM64 (Image imageAt scope Invocation Result)

namespace Parser

open Crypto.Kzg.FrFromBytes.ARM64 (AcceptPath RejectPath SamePublic public_accept public_reject public_valid prepared)

inductive Trace {base : Word} (c : Invocation base) : List InstructionObservation → Prop where
  | accept {a b d e} (valid : c.valid) (ran : AcceptPath c a b d e) :
      Trace c (a ++ b ++ [instructionObservation Crypto.Kzg.FrFromBytes.ARM64.call (prepared c.cpu)] ++ d ++ e)
  | reject {a b} (valid : ¬c.valid) (ran : RejectPath c a b) : Trace c (a ++ b)

theorem Trace.matched {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation} (first : Trace a left) (second : Trace b right) :
    left = right := by
  cases first with
  | accept ok trace =>
    cases second with
    | accept okB other => exact public_accept same ok okB trace other
    | reject noB _ => exact (noB ((public_valid same).mp ok)).elim
  | reject no trace =>
    cases second with
    | accept okB _ => exact (no ((public_valid same).mpr okB)).elim
    | reject noB other => exact public_reject same no noB trace other


/-- The real child run, its functional/ABI result in the child authority view,
    and its exact effect on every outer byte outside the child's write borrow. -/
structure Execution {base : Word} {s : State} (h : Passing base s)
    (events : List InstructionObservation) (out : State) : Prop where
  path : LinkedExecution (imageAt base) s events out
  bounded : events.length ≤ 256
  trace : Trace (projected h) events
  result : Result (projected h) (view (scope base s) out)
  frame : ∀ p, ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem execute {base : Word} {s : State} (h : Passing base s) :
    ∃ events out, Execution h events out := by
  let c := projected h
  have lift {events : List InstructionObservation} {last : State}
      (path : LinkedExecution (imageAt base) c.cpu events last)
      (bounded : events.length ≤ 256) (trace : Trace c events)
      (result : Result c last) : ∃ events out, Execution h events out := by
    obtain ⟨out, ran, exactView, frame⟩ := restore_linked_path (scope := scope base s) path s rfl
    exact ⟨events, out, ran, bounded, trace, exactView ▸ result, frame⟩
  by_cases valid : c.valid
  · have ready := Crypto.Kzg.FrFromBytes.ARM64.call_ready c valid
    obtain ⟨value, stored, agrees, pc, live⟩ := ready.multiply
    have frame := Crypto.Kzg.FrFromBytes.ARM64.return_frame ready value stored
    obtain ⟨a, b, d, e, path⟩ := Crypto.Kzg.FrFromBytes.ARM64.accept_path c valid ready pc live frame
    have bounded : (a ++ b ++ [instructionObservation Crypto.Kzg.FrFromBytes.ARM64.call
        (Crypto.Kzg.FrFromBytes.ARM64.prepared c.cpu)] ++ d ++ e).length ≤ 256 := by
      simp only [List.length_append, List.length_singleton, path.entry.event_count, path.prepare.event_count,
        path.multiply.event_count, path.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
      decide +kernel
    exact lift path.linked bounded (.accept valid path)
      (Crypto.Kzg.FrFromBytes.ARM64.serial_accept valid ready value stored agrees live frame)
  · obtain ⟨a, b, path⟩ := Crypto.Kzg.FrFromBytes.ARM64.reject_path c valid
    have bounded : (a ++ b).length ≤ 256 := by
      simp only [List.length_append, path.entryEvents.event_count, path.tail.event_count]
      decide +kernel
    exact lift path.linked bounded (.reject valid path) (Crypto.Kzg.FrFromBytes.ARM64.serial_reject c valid)

end Parser

end Crypto.Kzg.BlobToPoly.ARM64
