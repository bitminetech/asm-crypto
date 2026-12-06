import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

private theorem poly_keepsUnwritable {P : Addr → Prop} {s out events} (trace : BorrowedPolyTrace P s events out)
    (p : Addr) (immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction trace with
  | nil => rfl
  | @step s out op events one later ih =>
    have stable : (((op.step s).mem.perm p).w && !((op.step s).mem.perm p).x) = false := by
      rw [op.permissions]
      exact immutable
    exact (ih stable).trans (op.protected_cell s p one.permitted.1 immutable)

theorem SeedBorrowedTrace.keepsUnwritable {P : Addr → Prop} {s out events} (trace : SeedBorrowedTrace P s events out)
    (p : Addr) (immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction trace with
  | poly steps => exact poly_keepsUnwritable steps p immutable
  | @branch s r disp _ =>
    change (if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + disp} else s.advance 4).mem.cells p = s.mem.cells p
    split <;> rfl
  | @append s mid out a b before _ ih ih' =>
    have keep : ((mid.mem.perm p).w && !(mid.mem.perm p).x) = false := by
      rw [before.permissions p]
      exact immutable
    exact (ih' keep).trans (ih immutable)

theorem SeedBorrowedTrace.keepsRead {P : Addr → Prop} {s out events} (trace : SeedBorrowedTrace P s events out)
    (p : Addr) (bytes : Nat) (read : s.mem.canRead p bytes = true) : out.mem.canRead p bytes = true := by
  induction trace with
  | poly steps =>
    induction steps with
    | nil => exact read
    | @step s out op es one later ih =>
      exact ih ((op.memory_grants s p bytes).2 read)
  | @branch s r disp _ =>
    change (if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + disp} else s.advance 4).mem.canRead p bytes = true
    split <;> exact read
  | append _ _ ih ih' => exact ih' (ih read)

theorem CallerText.borrowed {image : List (Array UInt8)} {base : Addr} {extent : Nat} {P : Addr → Prop}
    {s out : CPU} {events} (text : CallerText image base extent s) (trace : SeedBorrowedTrace P s events out) :
    CallerText image base extent out := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j inside
    let p := base + BitVec.ofNat 64 j
    have executable : (s.mem.perm p).x = true :=
      (allPerm_true_iff _ _ _ _).mp text.exec j (by exact Nat.lt_of_lt_of_le inside text.length)
    have held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by simp [executable]
    change UInt8.ofBitVec (out.mem.read8 p) = _
    exact (congrArg UInt8.ofBitVec (read8_of_cell p (SeedBorrowedTrace.keepsUnwritable trace p held))).trans (text.loaded j inside)
  · change out.mem.allPerm (·.x) base extent = true
    rw [allPerm_eq_of_perm trace.permissions]
    exact text.exec

theorem seedPhase_keepsUnwritable {scope : Crypto.Baseline.BorrowScope} {s out : CPU}
    (phase : ScopedSeedPhase scope s out) (rights : ScopedPermissions scope s.mem)
    (p : Addr) (immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_, trace⟩ := phase rights
  exact SeedBorrowedTrace.keepsUnwritable trace p immutable

end Crypto.Ed25519.PublicKey.RISCV64
