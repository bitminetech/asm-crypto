import Proofs.BlsFp12MulLine.X86Fragments
import Proofs.BlsFp6Add.X86Replay
import Proofs.BlsFp6Sub.X86Replay
import Proofs.BlsFp6MulV.X86Linked
import Proofs.BlsFp6Mul.X86Authority
import Proofs.BlsFp2Add.X86Replay
import Proofs.BlsFp2Sub.X86Replay
import Proofs.BlsFp2MulNr.X86Linked

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess MemoryEffect platformState)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)

abbrev decoder := Crypto.P256.ModAdd.X86_64.decodeChunk

def anchor (s : Cpu) (op : Callee) : Cpu :=
  { s with rip := s.rip + BitVec.ofInt 64 op.x86Delta }

def callEvent (site : Site) (offset : Nat) (s : Cpu) : Event :=
  (s.rip, call site offset, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

inductive Image where
  | wrapper
  | multiply (which : BlsFp2Mul.X86_64.Image)
  | addition (which : BlsFp2Add.X86_64.Image)
  | subtract (which : BlsFp2Sub.X86_64.Image)
  | nonresidue (which : BlsFp2MulNr.X86_64.Image)
  | addition6 (which : BlsFp6Add.X86_64.Image)
  | subtract6 (which : BlsFp6Sub.X86_64.Image)
  | rotation6 (which : BlsFp6MulV.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .multiply image => image.bytes
  | .addition image => image.bytes
  | .subtract image => image.bytes
  | .nonresidue image => image.bytes
  | .addition6 image => image.bytes
  | .subtract6 image => image.bytes
  | .rotation6 image => image.bytes

def Image.addr (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .multiply image => image.address (anchor s .multiply2)
  | .addition image => image.address (anchor s .add2)
  | .subtract image => image.address (anchor s .subtract2)
  | .nonresidue image => image.address (anchor s .twist2)
  | .addition6 image => image.address (anchor s .add6)
  | .subtract6 image => image.address (anchor s .subtract6)
  | .rotation6 image => image.address (anchor s .rotate6)

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.addr start + BitVec.ofNat 64 i)

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | localSegment {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (front : Replay decoder x86Instructions start.rip a curr ops head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (site : Site) (off : Nat)
      (live : curr.ms = none)
      (fetched : fetch decoder x86Instructions start.rip curr = some (Crypto.BlsFp12MulLine.X86_64.call site off))
      (whereAt : curr.rip = start.rip + BitVec.ofNat 64 off)
      (target : canonical (callee site start.rip) = true)
      (grants : PermittedAccesses a curr (Crypto.BlsFp12MulLine.X86_64.call site off) (callEvent site off curr).2.2)
      (tail : Path start a (callState site off start.rip curr) events out) :
      Path start a curr (callEvent site off curr :: events) out
  | multiply {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .multiply2).rip)
      (front : BlsFp2Mul.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | addition {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .add2).rip)
      (front : BlsFp2Add.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | subtract {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .subtract2).rip)
      (front : BlsFp2Sub.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | nonresidue {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .twist2).rip)
      (front : BlsFp2MulNr.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | addition6 {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6Add.X86_64.Image, i.address child = (Image.addition6 i).addr start)
      (front : BlsFp6Add.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | subtract6 {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6Sub.X86_64.Image, i.address child = (Image.subtract6 i).addr start)
      (front : BlsFp6Sub.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | rotation6 {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6MulV.X86_64.Image, i.address child = (Image.rotation6 i).addr start)
      (front : BlsFp6MulV.X86_64.Path child a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | call site off live seen pc target grants _ ih => exact .call site off live seen pc target grants (ih back)
  | localSegment head _ ih => simpa only [List.append_assoc] using Path.localSegment head (ih back)
  | multiply pc head _ ih => simpa only [List.append_assoc] using Path.multiply pc head (ih back)
  | addition pc head _ ih => simpa only [List.append_assoc] using Path.addition pc head (ih back)
  | subtract pc head _ ih => simpa only [List.append_assoc] using Path.subtract pc head (ih back)
  | nonresidue pc head _ ih => simpa only [List.append_assoc] using Path.nonresidue pc head (ih back)
  | addition6 pc head _ ih => simpa only [List.append_assoc] using Path.addition6 pc head (ih back)
  | subtract6 pc head _ ih => simpa only [List.append_assoc] using Path.subtract6 pc head (ih back)
  | rotation6 pc head _ ih => simpa only [List.append_assoc] using Path.rotation6 pc head (ih back)

theorem Path.rights {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path start a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | call site off live fetched pc canonical grants tail ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact authorized_event rights (fun p hb => (grants.1 p hb).2)
        (fun a member p hb => (grants.2 a member p hb).2)
    · exact ih e after
  | localSegment head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | multiply _ head _ ih | addition _ head _ ih | subtract _ head _ ih | nonresidue _ head _ ih
  | addition6 _ head _ ih | subtract6 _ head _ ih | rotation6 _ head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights rights e h
    · exact ih e h

private theorem local_platform {start curr out : Cpu} {a : Authority} {ops events}
    (run : Replay decoder x86Instructions start.rip a curr ops events out) :
    platformState out = platformState curr := by
  induction run with
  | nil => rfl
  | @step s _ _ _ _ _ live _ shape _ _ _ ih => exact ih.trans (shape.platform s live)

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | call _ _ _ _ _ _ _ _ ih => exact ih
  | localSegment head _ ih => exact ih.trans (local_platform head)
  | multiply _ head _ ih | addition _ head _ ih | subtract _ head _ ih | nonresidue _ head _ ih
  | addition6 _ head _ ih | subtract6 _ head _ ih | rotation6 _ head _ ih =>
    exact ih.trans head.platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | localSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : ScheduledExecution decoder x86Instructions start.rip a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (site : Site) (off : Nat)
      (live : curr.ms = none)
      (fetched : fetch decoder x86Instructions start.rip {curr with mem := env.memory tick curr} =
        some (Crypto.BlsFp12MulLine.X86_64.call site off))
      (whereAt : curr.rip = start.rip + BitVec.ofNat 64 off)
      (target : canonical (callee site start.rip) = true)
      (grants : PermittedAccesses a curr (Crypto.BlsFp12MulLine.X86_64.call site off) (callEvent site off curr).2.2)
      (tail : ScheduledPath start a env (tick + 1)
        (step (Crypto.BlsFp12MulLine.X86_64.call site off) {curr with mem := env.memory tick curr}) events out) :
      ScheduledPath start a env tick curr (callEvent site off curr :: events) out
  | multiply {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .multiply2).rip)
      (front : BlsFp2Mul.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | addition {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .add2).rip)
      (front : BlsFp2Add.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | subtract {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .subtract2).rip)
      (front : BlsFp2Sub.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | nonresidue {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start .twist2).rip)
      (front : BlsFp2MulNr.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | addition6 {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6Add.X86_64.Image, i.address child = (Image.addition6 i).addr start)
      (front : BlsFp6Add.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | subtract6 {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6Sub.X86_64.Image, i.address child = (Image.subtract6 i).addr start)
      (front : BlsFp6Sub.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | rotation6 {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : ∀ i : BlsFp6MulV.X86_64.Image, i.address child = (Image.rotation6 i).addr start)
      (front : BlsFp6MulV.X86_64.ScheduledPath child a env tick curr head mid)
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
  | @localSegment curr mid out ops head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (held.code .wrapper) tick m same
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
  | @nonresidue child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp2MulNr.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      have addr : image.address child = (Image.nonresidue image).addr start := by
        cases image <;> simp only [BlsFp2MulNr.X86_64.Image.address, Image.addr, pc]
      rw [addr]
      exact held.code (Image.nonresidue image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .nonresidue pc scheduled after, borrowed⟩
  | @addition6 child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp6Add.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [pc image]
      exact held.code (Image.addition6 image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .addition6 pc scheduled after, borrowed⟩
  | @subtract6 child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp6Sub.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [pc image]
      exact held.code (Image.subtract6 image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .subtract6 pc scheduled after, borrowed⟩
  | @rotation6 child curr mid out head rest pc front _ ih =>
    have borrowedChild : BlsFp6MulV.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [pc image]
      exact held.code (Image.rotation6 image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .rotation6 pc scheduled after, borrowed⟩

  | @call curr out events site off live fetched whereAt target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code Image.wrapper)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (resume off start.rip)
    have afterBorrow : KeepsBorrowed scope (callState site off start.rip curr).mem.read (effect.apply incoming).read :=
      effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepEq : step (Crypto.BlsFp12MulLine.X86_64.call site off) {curr with mem := incoming} =
        {callState site off start.rip curr with mem := effect.apply incoming} :=
      call_effect site off start.rip _ live whereAt target
    rw [← stepEq] at tail
    exact ⟨final, .call site off live seen whereAt target grants tail, borrowed⟩

end Crypto.BlsFp12MulLine.X86_64
