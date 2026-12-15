import Proofs.BlsFinalExponentiation.X86Family

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.Keccak256 (byteLength)

variable [FeatureProfile]

theorem inverse_image_address (start child : Cpu) (pc : child.rip = (inverseAnchor start).rip)
    (image : BlsFp12Inverse.X86_64.Image) :
    image.address child = (Image.inverse image).address start := by
  cases image with
  | multiply i => exact BlsFp12Inverse.X86_64.multiply_address (start := inverseAnchor start) (child := BlsFp12Inverse.X86_64.anchor child BlsFp12Inverse.x86MulDelta) (by simp only [BlsFp12Inverse.X86_64.anchor, pc]) i
  | inverse i => exact BlsFp12Inverse.X86_64.inverse_address (start := inverseAnchor start) (child := BlsFp12Inverse.X86_64.anchor child BlsFp12Inverse.x86InverseDelta) (by simp only [BlsFp12Inverse.X86_64.anchor, pc]) i
  | negate i =>
    cases i <;> simp only [Image.address, BlsFp12Inverse.X86_64.Image.address, BlsFp12Inverse.X86_64.anchor, BlsFp6NegStandard.X86_64.Image.address, pc]
  | _ => simp only [Image.address, BlsFp12Inverse.X86_64.Image.address, BlsFp12Inverse.X86_64.anchor, pc]

theorem conjugate_image_address (start child : Cpu) (pc : child.rip = (conjugateAnchor start).rip)
    (image : BlsFp12Conjugate.X86_64.Image) :
    image.address child = (Image.conjugate image).address start := by
  cases image <;> simp only [Image.address, BlsFp12Conjugate.X86_64.Image.address, BlsFp12Conjugate.X86_64.childStart, BlsFp6NegStandard.X86_64.Image.address, pc]

theorem multiply_image_address (start child : Cpu) (pc : child.rip = (multiplyAnchor start).rip)
    (image : BlsFp12MulStandard.X86_64.Image) :
    image.address child = (Image.multiply image).address start := by
  cases image <;>
    simp only [Image.address, BlsFp12MulStandard.X86_64.Image.address, BlsFp12MulStandard.X86_64.anchor, pc]
  rename_i sub
  cases sub <;> simp [BlsFp6MulStandard.X86_64.Image.address, BlsFp6MulStandard.X86_64.anchor]

theorem frobenius_image_address (start child : Cpu) (pc : child.rip = (frobeniusAnchor start).rip)
    (image : BlsFp12Frobenius.X86_64.Image) :
    image.base child.rip = (Image.frobenius image).address start := by
  rw [pc]
  rfl

theorem power_image_address (start child : Cpu) (pc : child.rip = (powerAnchor start).rip)
    (image : BlsFp12CyclotomicPow.X86_64.Image) :
    image.address child = (Image.power image).address start := by
  cases image with
  | wrapper => exact pc
  | square i => exact BlsFp12CyclotomicPow.X86_64.square_image_address (powerAnchor start) (BlsFp12CyclotomicPow.X86_64.squareAnchor child) (by simp only [BlsFp12CyclotomicPow.X86_64.squareAnchor, pc]) i
  | multiply i => exact BlsFp12CyclotomicPow.X86_64.multiply_image_address (powerAnchor start) (BlsFp12CyclotomicPow.X86_64.multiplyAnchor child) (by simp only [BlsFp12CyclotomicPow.X86_64.multiplyAnchor, pc]) i

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.address start + BitVec.ofNat 64 i)

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | wrapper {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedReplay (wrapperFamily start.rip) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | inverse {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (inverseAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Inverse.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | conjugate {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (conjugateAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Conjugate.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | multiply {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (multiplyAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12MulStandard.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | frobenius {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (frobeniusAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Frobenius.X86_64.Path child.rip inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | power {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (powerAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12CyclotomicPow.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | wrapper head _ ih => simpa only [List.append_assoc] using Path.wrapper head (ih back)
  | inverse pc grants head _ ih => simpa only [List.append_assoc] using Path.inverse pc grants head (ih back)
  | conjugate pc grants head _ ih => simpa only [List.append_assoc] using Path.conjugate pc grants head (ih back)
  | multiply pc grants head _ ih => simpa only [List.append_assoc] using Path.multiply pc grants head (ih back)
  | frobenius pc grants head _ ih => simpa only [List.append_assoc] using Path.frobenius pc grants head (ih back)
  | power pc grants head _ ih => simpa only [List.append_assoc] using Path.power pc grants head (ih back)

omit [FeatureProfile] in
private theorem scope_subset {inner outer : Authority} {scope : BorrowScope}
    (access : Subset inner outer) (rights : ScopedAuthority scope outer) :
    ScopedAuthority scope inner :=
  ⟨fun p h => rights.read p (access.read p h),
   fun p h => rights.write p (access.write p h),
   fun p h => rights.exec p (access.exec p h)⟩

theorem Path.rights {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path start a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | wrapper head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | inverse _ grants head _ ih | conjugate _ grants head _ ih | multiply _ grants head _ ih | frobenius _ grants head _ ih | power _ grants head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights (scope_subset grants rights) e h
    · exact ih e h

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | wrapper head _ ih => exact ih.trans head.keeps_platform
  | inverse _ grants head _ ih | conjugate _ grants head _ ih | multiply _ grants head _ ih | frobenius _ grants head _ ih | power _ grants head _ ih => exact ih.trans head.platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | wrapper {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedSchedule (wrapperFamily start.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | inverse {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (inverseAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Inverse.X86_64.ScheduledPath child inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | conjugate {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (conjugateAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Conjugate.X86_64.ScheduledPath child inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | multiply {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (multiplyAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12MulStandard.X86_64.ScheduledPath child inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | frobenius {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (frobeniusAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Frobenius.X86_64.ScheduledPath child.rip inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | power {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (powerAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12CyclotomicPow.X86_64.ScheduledPath child inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out

theorem Path.scheduled {start s t : Cpu} {a : Authority} {events : List Event} (run : Path start a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath start a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @wrapper curr mid out head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (fun _ => held.code .wrapper) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .wrapper scheduled after, borrowed⟩
  | @inverse inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12Inverse.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [inverse_image_address start child pc]
      exact held.code (.inverse image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .inverse pc grants scheduled after, borrowed⟩
  | @conjugate inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12Conjugate.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [conjugate_image_address start child pc]
      exact held.code (.conjugate image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .conjugate pc grants scheduled after, borrowed⟩
  | @multiply inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12MulStandard.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [multiply_image_address start child pc]
      exact held.code (.multiply image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .multiply pc grants scheduled after, borrowed⟩
  | @frobenius inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12Frobenius.X86_64.ImageBorrow child.rip scope := by
      constructor
      intro image i inside
      rw [frobenius_image_address start child pc]
      exact held.code (.frobenius image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .frobenius pc grants scheduled after, borrowed⟩
  | @power inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12CyclotomicPow.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [power_image_address start child pc]
      exact held.code (.power image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .power pc grants scheduled after, borrowed⟩

end Crypto.BlsFinalExponentiation.X86_64
