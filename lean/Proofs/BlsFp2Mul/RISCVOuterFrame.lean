import Proofs.BlsFp2Mul.RISCVSchedule
import Proofs.BlsFp2Mul.RISCVInvocation

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private theorem replay_frames {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {events : List (List Access)} {scope : BorrowScope} (segment : Replay bytes base s events t)
    (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬ scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction segment with
  | nil => exact ⟨authority, fun _ _ => rfl⟩
  | @step s _ op _ _ allowed _ ih =>
    obtain ⟨kept, frame⟩ := ih (authority.preserved (op.permissions s))
    refine ⟨kept, fun p outside => (frame p outside).trans ?_⟩
    apply op.protected_cell s p allowed
    cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact False.elim (outside (authority.write p h))

theorem Path.outer_frame {start s t : CPU} {events : List (List Access)} {scope : BorrowScope}
    (run : Path start s events t) (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬ scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => exact ⟨authority, fun _ _ => rfl⟩
  | segment _ head _ ih =>
    obtain ⟨mid, before⟩ := replay_frames head authority
    obtain ⟨after, final⟩ := ih mid
    exact ⟨after, fun p outside => (final p outside).trans (before p outside)⟩

end Crypto.BlsFp2Mul.RISCV64
