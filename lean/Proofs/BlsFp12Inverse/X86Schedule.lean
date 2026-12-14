import Proofs.BlsFp6MulStandard.X86Schedule
import Proofs.BlsFp12Inverse.X86Invocation
import Proofs.BlsFp6Inverse.X86Schedule

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedSchedule)

set_option maxRecDepth 22000
open Crypto.X86_64 (Event Environment ReportedAccess MemoryEffect platformState)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.address start + BitVec.ofNat 64 i)

theorem imageBorrow {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scope c.cpu) :=
  ⟨fun image i fits => .inl (.inl ⟨image, caller_region_contains_offset (image.region c.cpu)
      (c.codeValid image) i fits⟩)⟩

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
  | multiply _ head _ ih | negate _ head _ ih | inverse _ head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights rights e h
    · exact ih e h

  | subtract _ head _ ih | rotate _ head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h

private theorem local_platform {start curr out : Cpu} {a : Authority} {ops events}
    (run : Replay decoder selectedInstructions start.rip a curr ops events out) :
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
  | multiply _ head _ ih | negate _ head _ ih | inverse _ head _ ih =>
    exact ih.trans head.platform

  | subtract _ head _ ih | rotate _ head _ ih =>
    exact ih.trans head.keeps_platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | localSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : ScheduledExecution decoder selectedInstructions start.rip a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (site : Site) (off : Nat)
      (live : curr.ms = none)
      (fetched : fetch decoder selectedInstructions start.rip {curr with mem := env.memory tick curr} =
        some (Crypto.BlsFp12Inverse.X86_64.call site off))
      (whereAt : curr.rip = start.rip + BitVec.ofNat 64 off)
      (target : canonical (callee site start.rip) = true)
      (grants : PermittedAccesses a curr (Crypto.BlsFp12Inverse.X86_64.call site off) (callEvent site off curr).2.2)
      (tail : ScheduledPath start a env (tick + 1)
        (step (Crypto.BlsFp12Inverse.X86_64.call site off) {curr with mem := env.memory tick curr}) events out) :
      ScheduledPath start a env tick curr (callEvent site off curr :: events) out
  | multiply {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86MulDelta).rip)
      (front : BlsFp6MulStandard.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | subtract {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start (if hasADX then x86ShaSubDelta else x86SubDelta)).rip)
      (front : LinkedSchedule (BlsFp6SubStandard.X86_64.family hasADX child.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | rotate {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86RotateDelta).rip)
      (front : LinkedSchedule (BlsFp6MulVStandard.X86_64.family hasADX child.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | negate {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start (if hasADX then x86ShaNegDelta else x86NegDelta)).rip)
      (front : BlsFp6NegStandard.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | inverse {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86InverseDelta).rip)
      (front : BlsFp6Inverse.X86_64.ScheduledPath child a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out

theorem multiply_address {start child : Cpu}
    (pc : child.rip = (anchor start x86MulDelta).rip) (image : BlsFp6MulStandard.X86_64.Image) :
    image.address child = (Image.multiply image).address start := by
  cases image <;> simp only [Image.address, BlsFp6MulStandard.X86_64.Image.address,
    BlsFp6MulStandard.X86_64.anchor, pc]
  all_goals rfl

set_option maxRecDepth 14000 in
theorem negate_address {start child : Cpu}
    (pc : child.rip = (anchor start (if hasADX then x86ShaNegDelta else x86NegDelta)).rip) (image : BlsFp6NegStandard.X86_64.Image) :
    image.address child = (Image.negate image).address start := by
  cases image <;> simp only [Image.address, BlsFp6NegStandard.X86_64.Image.address, pc]

set_option maxRecDepth 14000 in
theorem inverse_address {start child : Cpu}
    (pc : child.rip = (anchor start x86InverseDelta).rip) (image : BlsFp6Inverse.X86_64.Image) :
    image.address child = (Image.inverse image).address start := by
  cases image <;> simp only [Image.address, BlsFp6Inverse.X86_64.Image.address, BlsFp6Inverse.X86_64.anchor,
    BlsFp6Inverse.X86_64.inverseBase, pc]
  all_goals
    rename_i nested
    cases nested <;> rfl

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
    have childHeld : BlsFp6MulStandard.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [multiply_address pc]
      exact held.code (Image.multiply image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights childHeld tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .multiply pc scheduled after, borrowed⟩
  | @subtract child curr mid out head rest pc front _ ih =>
    have childHeld (image : BlsFp6SubStandard.X86_64.ImageId) (i : Nat)
        (inside : i < byteLength ((BlsFp6SubStandard.X86_64.family hasADX child.rip).bytes image)) :
        scope.protected ((BlsFp6SubStandard.X86_64.family hasADX child.rip).address image + BitVec.ofNat 64 i) := by
      rw [pc]
      cases image with
      | wrapper => exact held.code (Image.subtract .wrapper) i inside
      | child part =>
        cases part <;> exact held.code (Image.subtract (.child _)) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights childHeld tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .subtract pc scheduled after, borrowed⟩
  | @rotate child curr mid out head rest pc front _ ih =>
    have childHeld (image : BlsFp6MulVStandard.X86_64.SegmentId) (i : Nat)
        (inside : i < byteLength ((BlsFp6MulVStandard.X86_64.family hasADX child.rip).bytes image)) :
        scope.protected ((BlsFp6MulVStandard.X86_64.family hasADX child.rip).address image + BitVec.ofNat 64 i) := by
      rw [pc]
      cases image with
      | wrapper => exact held.code (Image.rotate .wrapper) i inside
      | child part =>
        cases part <;> exact held.code (Image.rotate (.child _)) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights childHeld tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .rotate pc scheduled after, borrowed⟩
  | @negate child curr mid out head rest pc front _ ih =>
    have childHeld : BlsFp6NegStandard.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [negate_address pc]
      exact held.code (Image.negate image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights childHeld tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .negate pc scheduled after, borrowed⟩
  | @inverse child curr mid out head rest pc front _ ih =>
    have childHeld : BlsFp6Inverse.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [inverse_address pc]
      exact held.code (Image.inverse image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights childHeld tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .inverse pc scheduled after, borrowed⟩
  | @call curr out events site off live fetched whereAt target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code Image.wrapper)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (resume off start.rip)
    have afterBorrow : KeepsBorrowed scope (callState site off start.rip curr).mem.read (effect.apply incoming).read :=
      effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepEq : step (Crypto.BlsFp12Inverse.X86_64.call site off) {curr with mem := incoming} =
        {callState site off start.rip curr with mem := effect.apply incoming} :=
      call_effect site off start.rip _ live whereAt target
    rw [← stepEq] at tail
    exact ⟨final, .call site off live seen whereAt target grants tail, borrowed⟩

end Crypto.BlsFp12Inverse.X86_64
