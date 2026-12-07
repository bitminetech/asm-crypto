import Proofs.SHA512Blocks.RISCV64SeedFinalization
import Proofs.SHA512Block.RISCV64SeedFinalFrameDecode

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace)

theorem finalFrameParcels :
    final.take 14 = seedFinalizeFrameImage ∧
      (final.drop 94 |>.take 1) = seedFinalizeStatusImage ∧
      final.drop 95 = seedFinalizeReturnImage := by decide +kernel

def finalClosing (s : CPU) := execute seedFinalizeStatus (emittedSeed (seedFinalizeEntered s))
def finalReturned (s : CPU) := execute (callerLeave 0) (finalClosing s)

structure FixedFinalFrame (s : CPU) where
  save : Part seedFinalizeFrameImage (callerEnter 0) s
  body : FixedFinalPlacement (seedFinalizeEntered s)
  status : Part seedFinalizeStatusImage seedFinalizeStatus (emittedSeed (seedFinalizeEntered s))
  restore : Part seedFinalizeReturnImage (callerLeave 0) (finalClosing s)

set_option maxRecDepth 8192 in
theorem fixedFinalFrame_borrowed {scope : BorrowScope} (s : CPU) (inv : FixedFinalFrame s)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (finalReturned s) := by
  have save : ScopedSeedPhase scope s (seedFinalizeEntered s) :=
    ScopedSeedPhase.segment inv.save seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode
  obtain ⟨a, opened⟩ := BorrowedPhase.fromSeed save rights
  have bodyRights := rights.preserved opened.permissions
  obtain ⟨b, emitted⟩ := fixedFinal_borrowed (seedFinalizeEntered s) inv.body bodyRights
  have status : ScopedSeedPhase scope (emittedSeed (seedFinalizeEntered s)) (finalClosing s) :=
    ScopedSeedPhase.segment inv.status seedFinalize_status_checked.1 seedFinalize_status_checked.2 seedFinalizeStatus_decode
  have restore : ScopedSeedPhase scope (finalClosing s) (finalReturned s) :=
    ScopedSeedPhase.segment inv.restore seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode
  obtain ⟨c, finished⟩ := BorrowedPhase.fromSeed (status.trans restore) (bodyRights.preserved emitted.permissions)
  exact ⟨a ++ b ++ c, (opened.append emitted).append finished⟩

theorem finalReturn_status (s : CPU) : (finalReturned s).reg 10#5 = 0#64 :=
  (callerLeave_keeps_status (finalClosing s) 0).trans
    (seedFinalizeStatus_effect (emittedSeed (seedFinalizeEntered s))).1

end Crypto.SHA512Blocks.RISCV64.Caller
