import Proofs.Ed25519PublicKey.CallerGeometry
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame
import Proofs.Ed25519PublicKey.ARM64ScheduledLocalResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

attribute [local irreducible] publicKeyReturned

set_option maxRecDepth 8192 in
theorem publicKey_scheduledFrame {windows base s}
    (placement : PublicKeyPlacement windows base s)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedSchedule env 0 s events out ∧
      CPUProjection (publicKeyReturned windows base s) = CPUProjection out ∧
      SameCellsOn (publicKeyScope windows base s).protected (publicKeyReturned windows base s).mem out.mem ∧
      ∀ p, (publicKeyScope windows base s).protected p →
        ¬(publicKeyScope windows base s).exclusive p → out.mem.cells p = s.mem.cells p := by
  obtain ⟨events, serial⟩ := (publicKey_replays windows base s placement).linked
  obtain ⟨out, schedule, sameCPU, sameCells, frame⟩ := serial.scheduledFrame scope env
  exact ⟨events, out, schedule, sameCPU, sameCells, frame⟩

set_option maxRecDepth 8192 in
theorem publicKey_scheduledKeepsShared {windows base s}
    (placement : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedSchedule env 0 s events out ∧
      CPUProjection (publicKeyReturned windows base s) = CPUProjection out ∧
      SameCellsOn (publicKeyScope windows base s).protected (publicKeyReturned windows base s).mem out.mem ∧
      ∀ p, (publicKeyScope windows base s).shared p → out.mem.cells p = s.mem.cells p := by
  obtain ⟨events, out, scheduled, cpu, cells, frame⟩ := publicKey_scheduledFrame placement scope env
  exact ⟨events, out, scheduled, cpu, cells, fun p held =>
    frame p (.inl held) (geometry.separates p held)⟩

end Crypto.Ed25519.PublicKey.ARM64
