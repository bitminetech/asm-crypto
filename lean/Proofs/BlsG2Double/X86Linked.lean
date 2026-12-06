import Proofs.BlsG2Double.X86Entry
import Proofs.BlsG1Double.X86Linked
import Proofs.BlsFp6Mul.X86Authority
import Proofs.BlsFp2Add.X86Replay
import Proofs.BlsFp2Sub.X86Replay
import Proofs.BlsFp2Square.X86Linked

namespace Crypto.BlsG2Double.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess MemoryEffect platformState)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG1Double (Stage stages)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)

def anchor (s : Cpu) (op : Callee) : Cpu :=
  { s with rip := s.rip + BitVec.ofInt 64 (Callee.delta op) }

def wrapperBytes := x86Instructions.take code.length

/-- Reuse the scalar/CMOV semantics with the exact G2 fetch image. -/
def family (base : Val) : Family Unit where
  bytes := fun _ => wrapperBytes
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => BlsG1Double.X86_64.Form .wrapper
  observes := fun _ => BlsG1Double.X86_64.wrapperAccesses
  observes_overlay _ := (BlsG1Double.X86_64.family base).observes_overlay .wrapper
  memory_effect := by
    intro _ i
    exact (BlsG1Double.X86_64.family base).memory_effect (r := .wrapper) (i := i)
  platform := by
    intro _ i
    exact (BlsG1Double.X86_64.family base).platform (r := .wrapper) (i := i)

abbrev wrapperAccesses := BlsG1Double.X86_64.wrapperAccesses

abbrev wrapper_observes := BlsG1Double.X86_64.wrapper_observes

inductive Image where
  | wrapper
  | multiply (which : BlsFp2Mul.X86_64.Image)
  | addition (which : BlsFp2Add.X86_64.Image)
  | subtract (which : BlsFp2Sub.X86_64.Image)
  | square (which : BlsFp2Square.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => wrapperBytes
  | .multiply image => image.bytes
  | .addition image => image.bytes
  | .subtract image => image.bytes
  | .square image => image.bytes

def Image.addr (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .multiply image => image.address (anchor s .mul)
  | .addition image => image.address (anchor s .add)
  | .subtract image => image.address (anchor s .sub)
  | .square image => image.address (anchor s .square)

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.addr start + BitVec.ofNat 64 i)

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | localSegment {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedReplay (family start.rip) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | multiply {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .mul).rip)
      (front : BlsFp2Mul.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | addition {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .add).rip)
      (front : BlsFp2Add.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | subtract {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .sub).rip)
      (front : BlsFp2Sub.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | square {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .square).rip)
      (front : BlsFp2Square.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | localSegment head _ ih => simpa only [List.append_assoc] using Path.localSegment head (ih back)
  | multiply pc head _ ih => simpa only [List.append_assoc] using Path.multiply pc head (ih back)
  | addition pc head _ ih => simpa only [List.append_assoc] using Path.addition pc head (ih back)
  | subtract pc head _ ih => simpa only [List.append_assoc] using Path.subtract pc head (ih back)
  | square pc head _ ih => simpa only [List.append_assoc] using Path.square pc head (ih back)

theorem Path.rights {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path start a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | localSegment head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | multiply _ head _ ih | addition _ head _ ih | subtract _ head _ ih | square _ head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights rights e h
    · exact ih e h

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | localSegment head _ ih => exact ih.trans head.keeps_platform
  | multiply _ head _ ih | addition _ head _ ih | subtract _ head _ ih | square _ head _ ih =>
    exact ih.trans head.platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | localSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedSchedule (family start.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | multiply {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .mul).rip)
      (front : BlsFp2Mul.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | addition {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .add).rip)
      (front : BlsFp2Add.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | subtract {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .sub).rip)
      (front : BlsFp2Sub.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | square {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .square).rip)
      (front : BlsFp2Square.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out

set_option maxRecDepth 14000 in
theorem Path.scheduled {start s t : Cpu} {a : Authority} {events : List Event} (run : Path start a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath start a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @localSegment curr mid out head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (fun _ => held.code .wrapper) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .localSegment scheduled after, borrowed⟩
  | @multiply child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp2Mul.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      have addr : image.address child = (Image.multiply image).addr start := by
        cases image <;> simp only [BlsFp2Mul.X86_64.Image.address, Image.addr, pc]
      rw [addr]
      exact held.code (Image.multiply image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .multiply pc scheduled after, borrowed⟩
  | @addition child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp2Add.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      have addr : image.address child = (Image.addition image).addr start := by
        cases image <;> simp only [BlsFp2Add.X86_64.Image.address, Image.addr, pc,
          BlsFp2Add.X86_64.calleeAddr]
      rw [addr]
      exact held.code (Image.addition image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .addition pc scheduled after, borrowed⟩
  | @subtract child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp2Sub.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      have addr : image.address child = (Image.subtract image).addr start := by
        cases image <;> simp only [BlsFp2Sub.X86_64.Image.address, Image.addr, pc,
          BlsFp2Sub.X86_64.calleeAddr]
      rw [addr]
      exact held.code (Image.subtract image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .subtract pc scheduled after, borrowed⟩
  | @square child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp2Square.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      have addr : image.address child = (Image.square image).addr start := by
        cases image <;> simp only [BlsFp2Square.X86_64.Image.address, Image.addr, pc]
      rw [addr]
      exact held.code (Image.square image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .square pc scheduled after, borrowed⟩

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

def sites : List (Stage × Nat) := List.zip stages x86Calls

def scheduledSites : List (Stage × Nat) → Nat → Bool
  | [], start => start == 542
  | (stage,site) :: rest, start =>
    (start + argumentBytes stage == site) && fragment start (arguments stage) &&
      decide (instructionAt site = some (call stage site)) && scheduledSites rest (site+5)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 16000000 in
theorem exact_sites : scheduledSites sites 23 = true := by decide +kernel

def zeroOffset : Nat := 542
def selectionOffset : Nat := zeroOffset + ((zeroTest.map Instr.len).sum)
def releaseOffset : Nat := selectionOffset + ((select.map Instr.len).sum)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 16000000 in
theorem wrapper_sites :
    fragment 0 capture = true ∧ fragment zeroOffset zeroTest = true ∧
      fragment selectionOffset select = true ∧ fragment releaseOffset release = true := by
  decide +kernel

end Crypto.BlsG2Double.X86_64
