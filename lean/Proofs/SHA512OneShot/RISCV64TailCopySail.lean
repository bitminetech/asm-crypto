import Proofs.SHA512Block.RISCV64SeedUpdateSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

structure TailCopyPlacement (s : CPU) (total : Nat) where
  guard : ∀ i : Fin (total + 1), SegmentAccess seedCopyGuardImage [seedCopyGuard] (runSeedCopy s i.val)
    (seedCopyAfterGuard (runSeedCopy s i.val))
  byteMove : ∀ i : Fin total, SegmentAccess seedCopyMoveImage seedCopyMove (seedCopyAfterGuard (runSeedCopy s i.val))
    (execute seedCopyMove (seedCopyAfterGuard (runSeedCopy s i.val)))

private def copyPublicRegs : List Reg := [0, 2, 6, 7, 9]
private def guardOutputs := (publicPath [seedCopyGuard] copyPublicRegs).getD []
private def moveOutputs := (publicPath seedCopyMove guardOutputs).getD []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem tailCopyPrefix_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (total : Nat) (ps : TailCopyPlacement s total) (pt : TailCopyPlacement t total)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 6, 7, 9] s t) (n : Nat) (bound : n ≤ total) :
    ∃ es, BorrowedSailTrace a.protected s es (runSeedCopy s n) ∧
      BorrowedSailTrace b.protected t es (runSeedCopy t n) ∧ PublicFlow [0, 2, 6, 7, 9] (runSeedCopy s n) (runSeedCopy t n) ∧ es.length ≤ n * 32 := by
  have guardFlow : publicPath [seedCopyGuard] copyPublicRegs = some guardOutputs := by decide +kernel
  have moveFlow : publicPath seedCopyMove guardOutputs = some moveOutputs := by decide +kernel
  have known : ∀ r : Reg, r ∈ copyPublicRegs → r ∈ moveOutputs := by decide +kernel
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, doneS, doneT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, guardS, guardT, guarded, c0⟩ := borrowedSegment_matchedPublic_count (ps.guard ⟨n, by omega⟩) (pt.guard ⟨n, by omega⟩)
      (rs.preserved doneS.permissions) (rt.preserved doneT.permissions)
      (by decide +kernel) (by decide +kernel) copyGuard_decode guardFlow ready
    have beforeS := doneS.append guardS
    have beforeT := doneT.append guardT
    obtain ⟨_, moveS, moveT, moved, c1⟩ := borrowedSegment_matchedPublic_count (ps.byteMove ⟨n, by omega⟩) (pt.byteMove ⟨n, by omega⟩)
      (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
      (by decide +kernel) (by decide +kernel) copyMove_decode moveFlow guarded
    rw [move_then_jump s n] at moveS
    rw [move_then_jump t n] at moveT
    rw [move_then_jump s n, move_then_jump t n] at moved
    refine ⟨_, beforeS.append moveS, beforeT.append moveT, ⟨moved.pc, fun r h => moved.regs r (known r h)⟩, ?_⟩
    simp only [List.length_append, c0, c1]
    have step : [seedCopyGuard].length + seedCopyMove.length ≤ 32 := by decide +kernel
    omega

attribute [local irreducible] runSeedCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem tailCopy_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (total : Nat) (ps : TailCopyPlacement s total) (pt : TailCopyPlacement t total)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 6, 7, 9] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedCopyAfterGuard (runSeedCopy s total)) ∧
      BorrowedSailTrace b.protected t es (seedCopyAfterGuard (runSeedCopy t total)) ∧ es.length ≤ total * 32 + 1 := by
  obtain ⟨_, copyS, copyT, copied, c0⟩ := tailCopyPrefix_sailTracePublic total ps pt rs rt same total (by omega)
  have guardFlow : publicPath [seedCopyGuard] copyPublicRegs = some guardOutputs := by decide +kernel
  obtain ⟨_, exitS, exitT, _, c1⟩ := borrowedSegment_matchedPublic_count (s := runSeedCopy s total) (t := runSeedCopy t total)
    (ps.guard ⟨total, by omega⟩) (pt.guard ⟨total, by omega⟩)
    (rs.preserved copyS.permissions) (rt.preserved copyT.permissions)
    (by decide +kernel) (by decide +kernel) copyGuard_decode guardFlow copied
  refine ⟨_, copyS.append exitS, copyT.append exitT, ?_⟩
  simp only [List.length_append, c1, List.length_singleton]
  omega

end Crypto.SHA512OneShot.RISCV64
