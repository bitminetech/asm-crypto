import Models.Ed25519ScalarMulImage
import Models.Ed25519ScalarAddImage
import Models.Secp256k1ModSubImage
import Proofs.P256PointLoad.X86CallPath
import Proofs.P256PointLoad.ARMCallCode
import Proofs.P256ModMul.X86Replay
import Proofs.ModularSub.X86Effects
import Proofs.X86_64.LinkedExecution
import Proofs.Poly1305.X86TraceFragment

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.X86_64 (Event MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (Replay fetch)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

inductive Image where
  | parent
  | field (op : FieldOp)

def operationAt (i : Fin 9) : FieldOp :=
  #[.mul, .mul, .mul, .mul, .add, .add, .sub, .add, .mul][i]

def fieldOffset : FieldOp → Nat
  | .mul => 0x1090
  | .add => 0x1460
  | .sub => 0x14d0

theorem target_operation (i : Fin 9) : targetOffset i = fieldOffset (operationAt i) := by
  have checked : ∀ j : Fin 9, targetOffset j = fieldOffset (operationAt j) := by decide +kernel
  exact checked i

def Image.bytes : Image → List (Array UInt8)
  | .parent => frameImage
  | .field .mul => Crypto.Ed25519.ScalarMulImage.X86_64.instructions
  | .field .add => Crypto.Ed25519.ScalarAdd.X86_64.instructions
  | .field .sub => Crypto.Secp256k1.ModSub.X86_64.instructions

def Image.address (base : Val) : Image → Val
  | .parent => base
  | .field op => base + BitVec.ofNat 64 (fieldOffset op)

def Image.decoder : Image → Array UInt8 → Option Instr
  | .parent => decodeChunk
  | .field _ => Crypto.Kzg.FrMul.X86_64.decodeChunk

inductive ImageForm : Image → Instr → Prop where
  | parent {i : Instr} (ok : Crypto.BlsFpNeg.X86_64.LocalForm i) : ImageForm .parent i
  | call (disp : Val) : ImageForm .parent ⟨.call (.rel disp), 5⟩
  | field {op : FieldOp} {i : Instr} (ok : Crypto.Kzg.FrMul.X86_64.LocalForm i) : ImageForm (.field op) i

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .parent, s, i =>
    match i with
    | ⟨.call (.rel _), 5⟩ => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
    | _ => Crypto.BlsFpNeg.X86_64.localAccesses s i
  | .field _, s, i => Crypto.Kzg.FrMul.X86_64.dataAccesses s i

private theorem observations_overlay (r : Image) (s : Cpu) (m : Mem) (i : Instr) :
    r.observes {s with mem := m} i = r.observes s i := by
  cases r with
  | parent =>
    simp only [Image.observes]
    split <;> first | rfl | exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay _ _ _
  | field _ => exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay _ _ _

theorem local_observations {i : Instr} (form : Crypto.BlsFpNeg.X86_64.LocalForm i) (s : Cpu) :
    Image.parent.observes s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
  cases form with
  | negate sym =>
    subst i
    rfl
  | scalar known =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := known
    change op = shape.op at eq
    subst op
    cases shape <;> rfl

private theorem image_effect {r : Image} {i : Instr} (form : ImageForm r i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | parent known =>
    rw [local_observations known] at observed
    exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s other data known live observed reads
  | field known =>
    exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data known live observed reads
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target, step_call_rel (s := {s with mem := other}) _ live target]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at observed
      obtain rfl := Option.some.inj observed
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, target, MemoryEffect.apply]

private theorem image_platform {r : Image} {i : Instr} (form : ImageForm r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | parent ok => exact ok.platform s live
  | field ok => exact ok.platform live
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, Cpu.halt, live, target, platformState]

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := ImageForm
  observes := Image.observes
  observes_overlay := observations_overlay
  memory_effect := image_effect
  platform := image_platform

theorem parent_linked {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk frameImage base a s ops events t) : LinkedReplay (family base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live found form seen grants _ later =>
    exact LinkedReplay.step (family := family base) (r := Image.parent) live found (.parent form)
      ((local_observations form _).trans seen) grants later

def parentTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (Image.parent.observes s i).getD []) :: parentTrace rest (step i s)

theorem parent_trace_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace, List.length_cons, ih]

theorem parent_trace {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk frameImage base a s ops events t) :
    events = parentTrace ops s := by
  induction path with
  | nil => rfl
  | @step s t i rest events data live found form seen grants tail ih =>
    have recorded : Image.parent.observes s i = some data :=
      (local_observations form s).trans seen
    simp only [parentTrace, recorded, Option.getD_some, ih]

theorem field_linked {base : Val} {a : Authority} {s t : Cpu} {op : FieldOp} {ops : List Instr} {events : List Event}
    (path : Crypto.X86_64.LocalReplay.Replay (Image.field op).bytes ((Image.field op).address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live found form seen grants _ later =>
    exact LinkedReplay.step (family := family base) (r := Image.field op) live found (.field form) seen grants later

theorem call_linked {base : Val} {a : Authority} {s : Cpu} (i : Fin 9) (live : s.ms = none)
    (coded : fetch decodeChunk frameImage base s = some (callInstruction i))
    (grants : PermittedAccesses a s (callInstruction i) (callEvent i s).2.2) :
    LinkedReplay (family base) a s [callEvent i s] (step (callInstruction i) s) :=
  LinkedReplay.step (family := family base) (r := Image.parent) live coded (.call (displacement i)) rfl grants (.nil _)

end Crypto.P256.PointLoad.X86_64
