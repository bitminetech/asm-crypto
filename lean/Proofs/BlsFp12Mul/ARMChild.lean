import Proofs.BlsFp12Mul.ARMMultiply
import Proofs.BlsFp12Mul.ARMRotate

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Neg (readFp6)

def IsScratch : Operand → Prop
  | .scratch _ => True
  | _ => False

instance (a : Operand) : Decidable (IsScratch a) := by
  cases a <;> unfold IsScratch <;> infer_instance

theorem scratch_operand {a : Operand} (h : IsScratch a) : ∃ i, a = .scratch i := by
  cases a <;> first | exact False.elim h | exact ⟨_, rfl⟩

def supportedSite : Site → Prop
  | ⟨.scratch _, _⟩ => True
  | ⟨.low, .add a b⟩ => IsScratch a ∧ IsScratch b
  | ⟨.low, _⟩ => False

instance (s : Site) : Decidable (supportedSite s) := by
  rcases s with ⟨d, op⟩
  cases d <;> cases op <;> unfold supportedSite <;> infer_instance

structure Ready (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (readFp6 m ((Operation.firstArg op).address l)).canonical
  second : ∀ b, Operation.secondArg op = some b → (readFp6 m (b.address l)).canonical

inductive ChildTrace (base : Word) (s : Arm64.State) :
    Arm64.State → Operation → List InstructionObservation → Prop where
  | multiply {out events p} {a b : Operand}
      (child : BlsFp6Mul.ARM64.Invocation p) (nativeOut : Arm64.State)
      (entry : child.cpu = view (BlsFp6Mul.ARM64.parameters p s) s)
      (observed : BlsFp6Mul.ARM64.Transcript p child.cpu nativeOut events) :
      ChildTrace base s out (.multiply a b) events
  | add {events} {a b : Operand}
      (observed : Replay (Image.addition.program base) s BlsFp6Add.ARM64.code events (runDecoded BlsFp6Add.ARM64.code s)) :
      ChildTrace base s (runDecoded BlsFp6Add.ARM64.code s) (.add a b) events
  | subtract {events} {a b : Operand}
      (observed : Replay (Image.subtract.program base) s BlsFp6Sub.ARM64.code events (runDecoded BlsFp6Sub.ARM64.code s)) :
      ChildTrace base s (runDecoded BlsFp6Sub.ARM64.code s) (.subtract a b) events
  | rotate {trace} {a : Operand} (boundary : BlsFp6MulV.ARM64.Boundary s)
      (observed : BlsFp6MulV.ARM64.Route s.pc s trace) :
      ChildTrace base s (BlsFp6MulV.ARM64.complete s) (.rotate a) (trace.events s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Word} (c : Invocation base) {s : Arm64.State} (site : Site)
    (placed : Loaded base s) (ctx : Context base c.cpu s)
    (here : Located base c.cpu s site) (ready : Ready (layout c.cpu) s.mem site.operation)
    (supported : supportedSite site) :
    ∃ out events, LinkedExecution base s events out ∧ ChildResult c.cpu s out site ∧
      ChildTrace base s out site.operation events := by
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    cases dst with
    | low => contradiction
    | scratch i =>
      obtain ⟨out, events, path, result, _, child, nativeOut, entry, trace⟩ :=
        multiply_execution c i a b here placed ctx ready.first (ready.second b rfl)
      exact ⟨out, events, path, result, .multiply child nativeOut entry trace⟩
  | add a b =>
    have aliases : (dst = .low → ∃ i, a = .scratch i) ∧
        (dst = .low → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro bad; cases bad), (by intro bad; cases bad)⟩
      | low => exact ⟨fun _ => scratch_operand supported.1, fun _ => scratch_operand supported.2⟩
    obtain ⟨events, path, result, observed⟩ :=
      Add.execute c dst a b here placed ctx ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, events, path, result, .add observed⟩
  | subtract a b =>
    cases dst with
    | low => contradiction
    | scratch i =>
      obtain ⟨events, path, result, observed⟩ :=
        Sub.execute c (.scratch i) a b here placed ctx ready.first (ready.second b rfl)
          (by intro bad; cases bad) (by intro bad; cases bad)
      exact ⟨_, events, path, result, .subtract observed⟩
  | rotate a =>
    cases dst with
    | low => contradiction
    | scratch i =>
      obtain ⟨trace, boundary, observed, path, result⟩ := Rotate.execution c i a here placed ctx ready.first
      exact ⟨_, trace.events s, path, result, .rotate boundary observed⟩

end Crypto.BlsFp12Mul.ARM64
