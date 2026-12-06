import Proofs.Ed25519PublicKey.RISCV64SHAFramePreservation
import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

theorem BorrowedSailTrace.keepsUnwritable {P : Addr → Prop} {s out events} (path : BorrowedSailTrace P s events out)
    (p : Addr) (immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step u v op event proof tail ih =>
    have next : ((((op.step u).mem.perm p).w) && !((op.step u).mem.perm p).x) = false := by
      rw [op.permissions]
      exact immutable
    exact (ih next).trans (op.protected_cell u p proof.permitted.permitted immutable)

private theorem nativeKeepsRead (op : NativeOp) (s : CPU) (p : Addr) (width : Nat)
    (read : s.mem.canRead p width = true) :
    (op.step s).mem.canRead p width = true := by
  cases op with
  | orImmediate => exact read
  | core invert =>
    cases invert with
    | shiftRight => exact read
    | core aes =>
      cases aes with
      | core poly => exact (poly.memory_grants s p width).2 read
      | loadUnsignedWord | setIfZero | xorImmediate => exact read
      | branchNonnegative r disp =>
        change (if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + disp} else s.advance 4).mem.canRead p width = true
        split <;> exact read

theorem BorrowedSailTrace.keepsRead {P : Addr → Prop} {s out events} (path : BorrowedSailTrace P s events out)
    (p : Addr) (width : Nat) (read : s.mem.canRead p width = true) :
    out.mem.canRead p width = true := by
  induction path with
  | nil => exact read
  | step _ tail ih => exact ih (nativeKeepsRead _ _ p width read)

theorem CallerText.native {image : List (Array UInt8)} {base : Addr} {extent : Nat} {P : Addr → Prop}
    {s out : CPU} {events} (text : CallerText image base extent s) (path : BorrowedSailTrace P s events out) :
    CallerText image base extent out := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j inside
    let p := base + BitVec.ofNat 64 j
    have executable : (s.mem.perm p).x = true :=
      (allPerm_true_iff _ _ _ _).mp text.exec j (Nat.lt_of_lt_of_le inside text.length)
    have held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by simp [executable]
    change UInt8.ofBitVec (out.mem.read8 p) = _
    exact (congrArg UInt8.ofBitVec (read8_of_cell p (path.keepsUnwritable p held))).trans (text.loaded j inside)
  · change out.mem.allPerm (·.x) base extent = true
    rw [allPerm_eq_of_perm path.permissions]
    exact text.exec

end Crypto.Ed25519.PublicKey.RISCV64
