import Proofs.BlsFp12Frobenius.X86Control

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess MemoryEffect)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)

inductive Callee where
  | negate | multiply

def Callee.op : Callee → Instr
  | .negate => callNegate
  | .multiply => callMultiply

def Callee.offset : Callee → Nat
  | .negate => 154
  | .multiply => 174

def Callee.address (base : Val) : Callee → Val
  | .negate => negateSite base
  | .multiply => multiplySite base

def Callee.resume (base : Val) (callee : Callee) : Val := base + BitVec.ofNat 64 (callee.offset + 5)

def Callee.event (callee : Callee) (s : Cpu) : Event :=
  (s.rip, callee.op, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem Callee.effect (callee : Callee) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 callee.offset)
    (target : canonical (callee.address base) = true) :
    step callee.op s = callState s (callee.address base) (callee.resume base) := by
  cases callee
  · exact call_negate base s live pc target
  · exact call_multiply base s live pc target

structure ImageBorrow (base : Val) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.base base + BitVec.ofNat 64 i)

inductive Path (base : Val) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path base a s [] s
  | localSegment {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (front : Replay decodeChunk selectedInstructions base a curr ops head mid)
      (tail : Path base a mid rest out) : Path base a curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (callee : Callee)
      (live : curr.ms = none)
      (fetched : fetch decodeChunk selectedInstructions base curr = some callee.op)
      (atSite : curr.rip = base + BitVec.ofNat 64 callee.offset)
      (target : canonical (callee.address base) = true)
      (grants : PermittedAccesses a curr callee.op (callee.event curr).2.2)
      (tail : Path base a (callState curr (callee.address base) (callee.resume base)) events out) :
      Path base a curr (callee.event curr :: events) out
  | negate {curr mid out : Cpu} {head rest : List Event}
      (front : BlsFpNeg.X86_64.Standard.ActualRules.Replay BlsFpNeg.StandardImage.x86Instructions (negateSite base) a curr BlsFpNeg.X86_64.Standard.fullCode head mid)
      (tail : Path base a mid rest out) : Path base a curr (head ++ rest) out
  | multiply {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = multiplySite base)
      (front : BlsFp2MulStandard.X86_64.Path hasADX child a curr head mid)
      (tail : Path base a mid rest out) : Path base a curr (head ++ rest) out

theorem Path.append {base : Val} {curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path base a curr x mid) (back : Path base a mid y out) : Path base a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | call callee live fetch pc target grants _ ih => exact .call callee live fetch pc target grants (ih back)
  | localSegment head _ ih => simpa only [List.append_assoc] using Path.localSegment head (ih back)
  | negate head _ ih => simpa only [List.append_assoc] using Path.negate head (ih back)
  | multiply pc head _ ih => simpa only [List.append_assoc] using Path.multiply pc head (ih back)

theorem Path.rights {base : Val} {curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path base a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | call callee live fetched pc canonical grants tail ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact authorized_event rights (fun p hb => (grants.1 p hb).2) (fun a member p hb => (grants.2 a member p hb).2)
    · exact ih e after
  | localSegment head _ ih =>
    intro e h
    exact (List.mem_append.mp h).elim (head.borrowed_accesses rights e) (ih e)
  | negate head _ ih =>
    intro e h
    exact (List.mem_append.mp h).elim (head.borrowed_accesses rights e) (ih e)
  | multiply _ head _ ih =>
    intro e h
    exact (List.mem_append.mp h).elim (head.borrowed_accesses rights e) (ih e)

inductive ScheduledPath (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath base a env tick s [] s
  | localSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : ScheduledExecution decodeChunk selectedInstructions base a env tick curr head mid)
      (tail : ScheduledPath base a env (tick + head.length) mid rest out) :
      ScheduledPath base a env tick curr (head ++ rest) out
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (callee : Callee)
      (live : curr.ms = none)
      (fetched : fetch decodeChunk selectedInstructions base {curr with mem := env.memory tick curr} = some callee.op)
      (atSite : curr.rip = base + BitVec.ofNat 64 callee.offset)
      (target : canonical (callee.address base) = true)
      (grants : PermittedAccesses a curr callee.op (callee.event curr).2.2)
      (tail : ScheduledPath base a env (tick + 1) (step callee.op {curr with mem := env.memory tick curr}) events out) :
      ScheduledPath base a env tick curr (callee.event curr :: events) out
  | negate {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions (negateSite base) a env tick curr head mid)
      (tail : ScheduledPath base a env (tick + head.length) mid rest out) :
      ScheduledPath base a env tick curr (head ++ rest) out
  | multiply {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = multiplySite base)
      (front : Crypto.X86_64.Linked.LinkedSchedule (BlsFp2MulStandard.X86_64.family hasADX child.rip) a env tick curr head mid)
      (tail : ScheduledPath base a env (tick + head.length) mid rest out) :
      ScheduledPath base a env tick curr (head ++ rest) out

set_option maxRecDepth 14000 in
theorem Path.scheduled {base : Val} {s t : Cpu} {a : Authority} {events : List Event} (run : Path base a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow base scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath base a env tick {s with mem := m} events {t with mem := out} ∧ KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @localSegment curr mid out ops head rest front _ ih =>
    obtain ⟨mem, current, keeps⟩ := front.scheduled env rights (held.code .wrapper) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .localSegment current after, borrowed⟩
  | @negate curr mid out head rest front _ ih =>
    obtain ⟨mem, current, keeps⟩ := front.scheduled env rights (held.code .negate) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .negate current after, borrowed⟩
  | @multiply child curr mid out head rest pc front _ ih =>
    have borrowedChild (image : BlsFp2MulStandard.X86_64.ImageId) (i : Nat)
        (inside : i < Crypto.Keccak256.byteLength (BlsFp2MulStandard.X86_64.imageBytes hasADX image)) :
        scope.protected (BlsFp2MulStandard.X86_64.imageAddress hasADX child.rip image + BitVec.ofNat 64 i) := by
      rw [pc]
      exact held.code (Image.multiply image) i inside
    obtain ⟨mem, current, keeps⟩ := front.scheduled env rights borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .multiply pc current after, borrowed⟩
  | @call curr out events callee live fetched atSite target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code Image.wrapper)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (callee.resume base)
    have afterBorrow : KeepsBorrowed scope (callState curr (callee.address base) (callee.resume base)).mem.read
        (effect.apply incoming).read := effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepEq : step callee.op {curr with mem := incoming} =
        {callState curr (callee.address base) (callee.resume base) with mem := effect.apply incoming} :=
      callee.effect base _ live atSite target
    rw [← stepEq] at tail
    exact ⟨final, .call callee live seen atSite target grants tail, borrowed⟩

end Crypto.BlsFp12Frobenius.X86_64
