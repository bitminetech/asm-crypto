import Proofs.BlsG2Compress.X86Dispatch
import Proofs.BlsFpCanonical.X86StandardLinked
import Proofs.ModularAdd.X86Replay
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState scalar_platform_frame)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (localAccesses_overlay)
open Crypto.Keccak256 (byteLength)

def wrapperAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => Crypto.HMACSHA256.X86_64.localAccesses s i
  | _ => Crypto.P256.ModAdd.X86_64.dataAccesses s i

inductive Form : Unit → Instr → Prop where
  | wrapper {i : Instr} (op : Crypto.P256.ModAdd.X86_64.LocalForm i)
      (noCall : ∀ displacement, i.op ≠ .call (.rel displacement)) : Form () i
  | call (displacement : Val) : Form () ⟨.call (.rel displacement), 5⟩

private theorem modular_platform {i : Instr} (f : Crypto.P256.ModAdd.X86_64.LocalForm i)
    (s : Cpu) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases f with
  | scalar form => exact scalar_platform_frame _ _ form
  | selectRegister _ _ _ _ same =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setRip, Cpu.setReg, platformState]
  | select _ _ _ _ unlocked same =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setRip, Cpu.setReg, platformState]

private theorem modular_overlay (s : Cpu) (m : Mem) (i : Instr) :
    Crypto.P256.ModAdd.X86_64.dataAccesses {s with mem := m} i = Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
  unfold Crypto.P256.ModAdd.X86_64.dataAccesses
  split <;> rfl

theorem wrapper_observes (s : Cpu) (i : Instr) (fixed : ∀ d, i.op ≠ .call (.rel d)) :
    wrapperAccesses s i = Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
  unfold wrapperAccesses
  split
  · rename_i d found
    exact (fixed d found).elim
  · rfl

private theorem Form.memory_effect {r : Unit} {i : Instr} (form : Form r i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : wrapperAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | wrapper known noCall =>
    rw [wrapper_observes _ _ noCall] at observed
    exact Crypto.P256.ModAdd.X86_64.local_memory_effect s m i data known live observed reads
  | call d =>
    exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall d rfl).memory_effect s m data live observed reads

private theorem Form.platform {r : Unit} {i : Instr} (form : Form r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapper known _ => exact modular_platform known _ live
  | call d => exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall d rfl).platform s live

def family (base : Val) : Family Unit where
  bytes := fun _ => x86Instructions
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := Form
  observes := fun _ => wrapperAccesses
  observes_overlay _ s m i := by
    unfold wrapperAccesses
    split
    · exact localAccesses_overlay s m i
    · exact modular_overlay s m i
  memory_effect := Form.memory_effect
  platform := Form.platform

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions

def decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk x86Instructions

def tape : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | start, i :: rest => (start, i) :: tape (start + i.len) rest

set_option maxRecDepth 20000 in
theorem verified_tape : decoded = some (tape 0 program) := by decide +kernel

def instructionAt := Crypto.Keccak256.instructionAt (some (tape 0 program))

theorem decode_at_eq (offset : Nat) : decodeAt offset = instructionAt offset := by
  change Crypto.Keccak256.instructionAt decoded offset = _
  rw [verified_tape]
  rfl

end Crypto.BlsG2Compress.X86_64
