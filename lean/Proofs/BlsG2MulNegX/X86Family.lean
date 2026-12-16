import Proofs.BlsG2MulNegX.X86Replay
import Proofs.BlsG2Mul.X86StandardFamily
import Proofs.BlsG2Neg.X86Equal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG2Double (Callee)
open Crypto.Keccak256 (byteLength)

def mulAnchor (s : Cpu) := {s with rip := mulBase s.rip}

inductive FullImage where
  | wrapper
  | child (routine : BlsG2Mul.Standard.X86_64.FullImage)
  | neg (routine : BlsG2Neg.X86_64.Image)

def FullImage.bytes : FullImage → List (Array UInt8)
  | .wrapper => instructions
  | .child image => image.bytes
  | .neg image => image.bytes

def FullImage.addr (s : Cpu) : FullImage → Val
  | .wrapper => s.rip
  | .child image => image.addr (mulAnchor s)
  | .neg image => image.address (negBase s.rip)

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : FullImage) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.addr start + BitVec.ofNat 64 i)

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | localSegment {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedReplay (family start.rip) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | childSegment {curr mid out : Cpu} {head rest : List Event}
      (front : BlsG2Mul.Standard.X86_64.Path (mulAnchor start) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | negSegment {curr mid out : Cpu} {head rest : List Event}
      (front : BlsG2Neg.X86_64.LinkedReplay (negBase start.rip) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | localSegment head _ ih => simpa only [List.append_assoc] using Path.localSegment head (ih back)
  | childSegment head _ ih => simpa only [List.append_assoc] using Path.childSegment head (ih back)
  | negSegment head _ ih => simpa only [List.append_assoc] using Path.negSegment head (ih back)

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
  | childSegment head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights rights e h
    · exact ih e h
  | negSegment head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | localSegment head _ ih => exact ih.trans head.keeps_platform
  | childSegment head _ ih => exact ih.trans head.platform
  | negSegment head _ ih => exact ih.trans head.keeps_platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | localSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedSchedule (family start.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | childSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : BlsG2Mul.Standard.X86_64.ScheduledPath (mulAnchor start) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | negSegment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : BlsG2Neg.X86_64.LinkedSchedule (negBase start.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out

theorem Path.scheduled {start s t : Cpu} {a : Authority} {events : List Event} (run : Path start a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath start a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @localSegment curr mid out head rest front _ ih =>
    obtain ⟨mem,scheduled,keeps⟩ := front.scheduled env rights (fun _ => held.code .wrapper) tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.localSegment scheduled after,borrowed⟩
  | @childSegment curr mid out head rest front _ ih =>
    have nested : BlsG2Mul.Standard.X86_64.ImageBorrow (mulAnchor start) scope :=
      ⟨fun image => held.code (.child image)⟩
    obtain ⟨mem,scheduled,keeps⟩ := front.scheduled env rights nested tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.childSegment scheduled after,borrowed⟩
  | @negSegment curr mid out head rest front _ ih =>
    obtain ⟨mem,scheduled,keeps⟩ := front.scheduled env rights (fun i => held.code (.neg i)) tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.negSegment scheduled after,borrowed⟩

theorem Path.localRun {start s t : Cpu} {a : Authority} {events : List Event}
    (run : LinkedReplay (family start.rip) a s events t) : Path start a s events t := by
  simpa only [List.append_nil] using Path.localSegment (start := start) run (.nil _)

theorem Path.nestedRun {start s t : Cpu} {a : Authority} {events : List Event}
    (run : BlsG2Mul.Standard.X86_64.Path (mulAnchor start) a s events t) : Path start a s events t := by
  simpa only [List.append_nil] using Path.childSegment (start := start) run (.nil _)
theorem Path.negRun {start s t : Cpu} {a : Authority} {events : List Event}
    (run : BlsG2Neg.X86_64.LinkedReplay (negBase start.rip) a s events t) : Path start a s events t := by
  simpa only [List.append_nil] using Path.negSegment (start := start) run (.nil _)

end Crypto.BlsG2MulNegX.X86_64
