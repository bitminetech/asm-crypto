import Proofs.SHA512Block.RISCV64SeedFinalSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def zeroInputs : List Reg := [0, 2, 5, 8, 9, 18, 28]
private def zeroGuardKnown := (publicPath [seedPadGuard] zeroInputs).getD []
private def afterZeroKnown := (publicPath seedPadBody zeroGuardKnown).getD []

structure ZeroPadPlacement (n : Nat) (s : CPU) where
  guard : ∀ i : Fin (n + 1), SegmentAccess seedPadGuardImage [seedPadGuard]
    (runSeedZeroPad s i.val) (seedPadGuard.step (runSeedZeroPad s i.val))
  zero : ∀ i : Fin n, SegmentAccess seedPadBodyImage seedPadBody
    (seedPadGuard.step (runSeedZeroPad s i.val)) (execute seedPadBody (seedPadGuard.step (runSeedZeroPad s i.val)))

attribute [local irreducible] runSeedZeroPad

set_option maxRecDepth 8192 in
theorem zeroPadPrefix_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (n : Nat) (ps : ZeroPadPlacement n s) (pt : ZeroPadPlacement n t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow zeroInputs s t)
    :
    ∃ es, BorrowedSailTrace a.protected s es (runSeedZeroPad s n) ∧
      BorrowedSailTrace b.protected t es (runSeedZeroPad t n) ∧ PublicFlow zeroInputs (runSeedZeroPad s n) (runSeedZeroPad t n) ∧ es.length ≤ n * 32 := by
  have guardFlow : publicPath [seedPadGuard] zeroInputs = some zeroGuardKnown := by decide +kernel
  have bodyFlow : publicPath seedPadBody zeroGuardKnown = some afterZeroKnown := by decide +kernel
  have subset : ∀ r : Reg, r ∈ zeroInputs → r ∈ afterZeroKnown := by decide +kernel
  induction n with
  | zero =>
    simp only [runSeedZeroPad]
    exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prevS, prevT, ready, prev⟩ := ih ⟨fun i => ps.guard (i.castLE (by omega)), fun i => ps.zero (i.castLE (by omega))⟩
      ⟨fun i => pt.guard (i.castLE (by omega)), fun i => pt.zero (i.castLE (by omega))⟩
    obtain ⟨_, guardS, guardT, guarded, c0⟩ := borrowedSegment_matchedPublic_count (ps.guard ⟨n, by omega⟩) (pt.guard ⟨n, by omega⟩)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions)
      (by decide +kernel) (by decide +kernel) padGuard_decode guardFlow ready
    have preS := prevS.append guardS
    have preT := prevT.append guardT
    obtain ⟨_, moreS, moreT, after, c1⟩ := borrowedSegment_matchedPublic_count (ps.zero ⟨n, by omega⟩) (pt.zero ⟨n, by omega⟩)
      (rs.preserved preS.permissions) (rt.preserved preT.permissions)
      (by decide +kernel) (by decide +kernel) padBody_decode bodyFlow guarded
    rw [padCycle_step s n] at moreS
    rw [padCycle_step t n] at moreT
    rw [padCycle_step s n, padCycle_step t n] at after
    refine ⟨_, preS.append moreS, preT.append moreT, ⟨after.pc, fun r h => after.regs r (subset r h)⟩, ?_⟩
    simp only [List.length_append, c0, c1]
    have step : [seedPadGuard].length + seedPadBody.length ≤ 32 := by decide +kernel
    omega

end Crypto.SHA512OneShot.RISCV64
