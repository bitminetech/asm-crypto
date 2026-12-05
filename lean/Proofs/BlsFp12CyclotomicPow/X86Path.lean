import Proofs.BlsFp12CyclotomicPow.X86Family

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.Keccak256 (byteLength)

theorem square_image_address (start child : Cpu) (pc : child.rip = (squareAnchor start).rip)
    (image : BlsFp12CyclotomicSquare.X86_64.Image) :
    image.addr child = (Image.square image).address start := by
  cases image <;>
    simp only [BlsFp12CyclotomicSquare.X86_64.Image.addr, BlsFp12CyclotomicSquare.X86_64.anchor, Image.address]
  all_goals first | exact pc | rename_i which; cases which <;> simpa [BlsFp2Mul.X86_64.Image.address,
    BlsFp2Add.X86_64.Image.address, BlsFp2Sub.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, pc]

theorem multiply_image_address (start child : Cpu) (pc : child.rip = (multiplyAnchor start).rip)
    (image : BlsFp12Mul.X86_64.Image) :
    image.addr child = (Image.multiply image).address start := by
  cases image <;>
    simp only [BlsFp12Mul.X86_64.Image.addr, BlsFp12Mul.X86_64.anchor, Image.address]
  all_goals first | exact pc | rename_i which; cases which <;>
    simp [BlsFp6Mul.X86_64.Image.addr, BlsFp6Mul.X86_64.anchor,
      BlsFp6Add.X86_64.Image.address, BlsFp6Sub.X86_64.Image.address, BlsFp6MulV.X86_64.Image.address,
      BlsFp6MulV.X86_64.child, BlsFp6MulV.X86_64.entered, pc]
  all_goals rename_i sub; cases sub <;>
    simp [BlsFp2Mul.X86_64.Image.address, BlsFp2Add.X86_64.Image.address,
      BlsFp2Sub.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, pc]

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.address start + BitVec.ofNat 64 i)

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | wrapper {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedReplay (wrapperFamily start.rip) a curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | square {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (squareAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12CyclotomicSquare.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out
  | multiply {inner : Authority} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (multiplyAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Mul.X86_64.Path child inner curr head mid)
      (tail : Path start a mid rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | wrapper head _ ih => simpa only [List.append_assoc] using Path.wrapper head (ih back)
  | square pc grants head _ ih => simpa only [List.append_assoc] using Path.square pc grants head (ih back)
  | multiply pc grants head _ ih => simpa only [List.append_assoc] using Path.multiply pc grants head (ih back)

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
  | square _ grants head _ ih | multiply _ grants head _ ih =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact head.rights (scope_subset grants rights) e h
    · exact ih e h

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | wrapper head _ ih => exact ih.trans head.keeps_platform
  | square _ grants head _ ih | multiply _ grants head _ ih => exact ih.trans head.platform

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | wrapper {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : LinkedSchedule (wrapperFamily start.rip) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | square {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (squareAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12CyclotomicSquare.X86_64.ScheduledPath child inner env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | multiply {inner : Authority} {tick : Nat} {child curr mid out : Cpu} {head rest : List Event}
      (located : child.rip = (multiplyAnchor start).rip)
      (access : Subset inner a)
      (front : BlsFp12Mul.X86_64.ScheduledPath child inner env tick curr head mid)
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
  | @wrapper curr mid out head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (fun _ => held.code .wrapper) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .wrapper scheduled after, borrowed⟩
  | @square inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12CyclotomicSquare.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [square_image_address start child pc]
      exact held.code (.square image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .square pc grants scheduled after, borrowed⟩
  | @multiply inner child curr mid out head rest pc grants front _ ih =>
    have borrowedChild : BlsFp12Mul.X86_64.ImageBorrow child scope := by
      constructor
      intro image i inside
      rw [multiply_image_address start child pc]
      exact held.code (.multiply image) i inside
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env (scope_subset grants rights) borrowedChild tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .multiply pc grants scheduled after, borrowed⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
