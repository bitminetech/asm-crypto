import Proofs.Ed25519PublicKey.ARM64PointMask
import Proofs.X25519Invert.ARM64Control

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)

open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)

def linkedControl (i : Arm64.Instr) : Bool :=
  match i with
  | .bl _ => true
  | _ => decide (i = scalarShift ∨ i = variableShift ∨ i = skipProduct)

def linkedInstruction (i : Arm64.Instr) : Bool :=
  Crypto.Poly1305.ARM64.localInstruction i || linkedControl i

inductive LinkedReplay : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) : s.status = .Running → LinkedReplay s [] s
  | step {s out : Arm64.State} {i : Arm64.Instr} {events : List InstructionObservation} {image : Arm64.Program} :
    linkedInstruction i = true → s.status = .Running → image.fetch s.pc = some i →
    image.fetchMem s.mem s.pc = some i →
    LinkedReplay (Arm64.execInstWithSvc Arm64.noSyscalls i s) events out →
    LinkedReplay s (instructionObservation i s :: events) out

def LinkedPath (s out : Arm64.State) : Prop := ∃ events, LinkedReplay s events out

theorem LinkedReplay.from {image s code events out} (native : Replay image s code events out)
    (forms : code.all linkedInstruction = true) : LinkedReplay s events out := by
  induction native with
  | nil s live => exact .nil s live
  | step live listed fetched rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    exact .step forms.1 live listed fetched (ih forms.2)

theorem LinkedReplay.append {s t out : Arm64.State} {before after : List InstructionObservation}
    (front : LinkedReplay s before t) (back : LinkedReplay t after out) :
    LinkedReplay s (before ++ after) out := by
  induction front with
  | nil => exact back
  | step form live listed fetched _ ih => exact .step form live listed fetched (ih back)

theorem LinkedPath.trans {s t out : Arm64.State} (front : LinkedPath s t) (back : LinkedPath t out) :
    LinkedPath s out := by
  obtain ⟨a, first⟩ := front
  obtain ⟨b, second⟩ := back
  exact ⟨a ++ b, first.append second⟩

theorem LinkedPath.from {image s code events out} (native : Replay image s code events out)
    (forms : code.all linkedInstruction = true) : LinkedPath s out :=
  ⟨events, LinkedReplay.from native forms⟩

end Crypto.Ed25519.PublicKey.ARM64
