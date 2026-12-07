import Proofs.SHA512Blocks.RISCV64SeedUpdate

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerLeave execute checkFragment decodeChunk)
open Crypto.RISCV64.SailPort (validPoly)
open Crypto.SHA512Block.RISCV64

def tailStart (s : CPU) := execute seedUpdateCopySetup s
def tailEnd (s : CPU) (count : Nat) := seedCopyAfterGuard (runSeedCopy (tailStart s) count)
def tailStatus (s : CPU) (count : Nat) := execute seedFinalizeStatus (tailEnd s count)
def tailReturned (s : CPU) (count : Nat) := execute (callerLeave 0) (tailStatus s count)

structure UpdateTailPlacement (s : CPU) (count : Nat) where
  setup : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup s (tailStart s)
  guard : ∀ i ≤ count, SegmentAccess seedCopyGuardImage [seedCopyGuard] (runSeedCopy (tailStart s) i)
    (seedCopyAfterGuard (runSeedCopy (tailStart s) i))
  move : ∀ i < count, SegmentAccess seedCopyMoveImage seedCopyMove (seedCopyAfterGuard (runSeedCopy (tailStart s) i))
    (execute seedCopyMove (seedCopyAfterGuard (runSeedCopy (tailStart s) i)))
  status : SegmentAccess seedUpdateStatusImage seedFinalizeStatus (tailEnd s count) (tailStatus s count)
  restore : SegmentAccess seedUpdateReturnImage (callerLeave 0) (tailStatus s count) (tailReturned s count)


private theorem move_checked :
    checkFragment seedCopyMoveImage 0 seedCopyMove = true ∧
      (seedCopyMoveImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem copyPrefix_borrowed {scope : BorrowScope} {s : CPU} {count : Nat}
    (place : UpdateTailPlacement s count) (n : Nat) (bound : n ≤ count) :
    ScopedSeedPhase scope (tailStart s) (runSeedCopy (tailStart s) n) := by
  induction n with
  | zero => exact .refl scope _
  | succ n ih =>
    have pre := ih (by omega)
    have guard := ScopedSeedPhase.segment (scope := scope) (place.guard n (by omega))
      copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
    have move := ScopedSeedPhase.segment (scope := scope) (place.move n (by omega))
      move_checked.1 move_checked.2 copyMove_decode
    rw [move_then_jump] at move
    exact pre.trans (guard.trans move)

set_option maxRecDepth 8192 in
theorem updateTail_borrowed {scope : BorrowScope} {s : CPU} {count : Nat}
    (place : UpdateTailPlacement s count) : ScopedSeedPhase scope s (tailReturned s count) := by
  have setup := ScopedSeedPhase.segment (scope := scope) place.setup
    copySetup_checked.1 copySetup_checked.2 copySetup_decode
  have copied := copyPrefix_borrowed (scope := scope) place count (Nat.le_refl count)
  have stop := ScopedSeedPhase.segment (scope := scope) (place.guard count (Nat.le_refl count))
    copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
  have status := ScopedSeedPhase.segment (scope := scope) place.status
    status_checked.1 status_checked.2 seedUpdateStatus_decode
  have restore := ScopedSeedPhase.segment (scope := scope) place.restore
    tail_checked.1 tail_checked.2 seedUpdateTail_decode
  exact setup.trans (copied.trans (stop.trans (status.trans restore)))

end Crypto.SHA512Blocks.RISCV64.Caller
