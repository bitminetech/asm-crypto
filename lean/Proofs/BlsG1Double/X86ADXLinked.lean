import Proofs.BlsG1Double.X86ADXSelect
import Proofs.BlsFpCanonical.X86Linked
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.BlsFpSub.X86StandardEntryPath
import Proofs.BlsFpMul.X86ADXReplay
import Proofs.BlsFpMul.X86ADXMachine
import Proofs.X86_64.LinkedExecution

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1Double.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState scalar_platform_frame)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (localAccesses_overlay)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper | add | sub | mul

def wrapperBytes := Crypto.BlsG1Double.StandardImage.x86ADXInstructions.take code.length

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => wrapperBytes
  | .add => Crypto.BlsFpAdd.StandardImage.x86Instructions
  | .sub => Crypto.BlsFpSub.StandardImage.x86Instructions
  | .mul => Crypto.BlsFpMul.Standard.x86ADXInstructions

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .add => base + BitVec.ofInt 64 Crypto.BlsG1Double.StandardImage.x86ADXAddDelta
  | .sub => base + BitVec.ofInt 64 Crypto.BlsG1Double.StandardImage.x86ADXSubDelta
  | .mul => base + BitVec.ofInt 64 Crypto.BlsG1Double.StandardImage.x86ADXMulDelta

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .add => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .sub => Crypto.BlsFpSub.X86_64.Standard.decodeChunk
  | .mul => Crypto.BlsFpMul.X86_64.ADX.decodeChunk

def wrapperAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => Crypto.HMACSHA256.X86_64.localAccesses s i
  | _ => Crypto.P256.ModAdd.X86_64.dataAccesses s i

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => wrapperAccesses
  | .add => Crypto.P256.ModAdd.X86_64.dataAccesses
  | .sub => Crypto.BlsFpNeg.X86_64.localAccesses
  | .mul => Crypto.BlsFpMul.X86_64.ADX.dataAccesses

inductive Form : Image → Instr → Prop where
  | wrapper {i : Instr} (op : Crypto.P256.ModAdd.X86_64.LocalForm i)
      (noCall : ∀ displacement, i.op ≠ .call (.rel displacement)) : Form .wrapper i
  | call (displacement : Val) : Form .wrapper ⟨.call (.rel displacement),5⟩
  | add {i : Instr} : Crypto.P256.ModAdd.X86_64.LocalForm i → Form .add i
  | sub {i : Instr} : Crypto.BlsFpNeg.X86_64.LocalForm i → Form .sub i
  | mul {i : Instr} : Crypto.BlsFpMul.X86_64.ADX.LocalForm i → Form .mul i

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

private theorem Form.memory_effect {r : Image} {i : Instr} (form : Form r i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | wrapper known noCall =>
    rw [Image.observes, wrapper_observes _ _ noCall] at observed
    exact Crypto.P256.ModAdd.X86_64.local_memory_effect s m i data known live observed reads
  | call d =>
    exact (Crypto.BlsFpCanonical.X86_64.LinkedForm.directCall d rfl).memory_effect s m data live observed reads
  | add known => exact Crypto.P256.ModAdd.X86_64.local_memory_effect s m i data known live observed reads
  | sub known => exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s m data known live observed reads
  | mul known => exact Crypto.BlsFpMul.X86_64.ADX.memory_effect i s m data known live observed reads

private theorem Form.platform {r : Image} {i : Instr} (form : Form r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapper known _ | add known => exact modular_platform known _ live
  | call d => exact (Crypto.BlsFpCanonical.X86_64.LinkedForm.directCall d rfl).platform s live
  | sub known =>
    cases known with
    | scalar leaf => exact scalar_platform_frame _ _ leaf
    | negate same =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.writeOperand, platformState, Flags.neg, Flags.fromResult]
  | mul known => exact known.platform live

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Form
  observes := Image.observes
  observes_overlay r s m i := by
    cases r with
    | wrapper =>
      simp only [Image.observes]
      unfold wrapperAccesses
      split
      · exact localAccesses_overlay s m i
      · exact modular_overlay s m i
    | add => exact modular_overlay s m i
    | sub => exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i
    | mul => exact Crypto.BlsFpMul.X86_64.ADX.local_accesses_overlay s m i
  memory_effect := Form.memory_effect
  platform := Form.platform

theorem lift_add {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (child : Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.StandardImage.x86Instructions (Image.add.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .add) live fetched (.add form) observed grants ih

theorem lift_sub {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (child : Crypto.BlsFpSub.X86_64.Standard.Replay Crypto.BlsFpSub.StandardImage.x86Instructions (Image.sub.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .sub) live fetched (.sub form) observed grants ih

theorem lift_mul {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (child : Crypto.BlsFpMul.X86_64.ADX.Replay (Image.mul.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .mul) live fetched (.mul form) observed grants ih

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Instr.len (byteLength wrapperBytes) 0 wrapperBytes

def decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk wrapperBytes

def tape : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | start, instruction :: rest => (start,instruction) :: tape (start+instruction.len) rest

theorem verified_tape : decoded = some (tape 0 code) := by decide +kernel

def fragment (offset : Nat) (ops : List Instr) : Bool :=
  let suffix := (tape 0 code).dropWhile fun pair => pair.1 < offset
  (suffix.head?.map Prod.fst == some offset) && decide (((suffix.take ops.length).map Prod.snd) = ops)

def instructionAt := Crypto.Keccak256.instructionAt (some (tape 0 code))

theorem decode_at_eq (offset : Nat) : decodeAt offset = instructionAt offset := by
  change Crypto.Keccak256.instructionAt decoded offset = _
  rw [verified_tape]
  rfl

def sites : List (Stage × Nat) := List.zip stages Crypto.BlsG1Double.StandardImage.x86ADXCalls

def scheduledSites : List (Stage × Nat) → Nat → Bool
  | [], start => start == 529
  | (stage,site) :: rest, start =>
    (start + argumentBytes stage == site) && fragment start (arguments stage) &&
      decide (instructionAt site = some (call stage site)) && scheduledSites rest (site+5)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 16000000 in
theorem exact_sites : scheduledSites sites 23 = true := by decide +kernel

def zeroOffset : Nat := 529
def selectionOffset : Nat := zeroOffset + ((zeroTest.map Instr.len).sum)
def releaseOffset : Nat := selectionOffset + ((select.map Instr.len).sum)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 16000000 in
theorem wrapper_sites :
    fragment 0 capture = true ∧ fragment zeroOffset zeroTest = true ∧
      fragment selectionOffset select = true ∧ fragment releaseOffset release = true := by
  decide +kernel

end Crypto.BlsG1Double.Standard.X86_64.ADX
