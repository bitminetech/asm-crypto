import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.SHA512Block.RISCV64SeedUpdate
import Proofs.SHA512Block.SailSHA512SeedUpdateInitialDecode
import Proofs.SHA512Block.SailSHA512SeedUpdateCheckBlocksDecode
import Proofs.SHA512Block.SailSHA512SeedUpdateCopySetupDecode
import Proofs.SHA512Block.SailSHA512SeedCopyGuardDecode
import Proofs.SHA512Block.SailSHA512SeedCopyMoveDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort

private theorem initial_checked :
    checkFragment seedUpdateInitialImage 0 seedUpdateInitial = true ∧
      (seedUpdateInitialImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem initial_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateInitialImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateInitialImage m n := by
  apply sha512seedupdateinitialDecodeAtStarts m profile
  have indexes : List.range seedUpdateInitialImage.length = checkedSHA512SeedUpdateInitialStarts :=
    Option.some.inj sha512seedupdateinitialDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem checkBlocks_checked :
    checkFragment seedUpdateCheckBlocksImage 0 seedUpdateCheckBlocks = true ∧
      (seedUpdateCheckBlocksImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem checkBlocks_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateCheckBlocksImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateCheckBlocksImage m n := by
  apply sha512seedupdatecheckblocksDecodeAtStarts m profile
  have indexes : List.range seedUpdateCheckBlocksImage.length = checkedSHA512SeedUpdateCheckBlocksStarts :=
    Option.some.inj sha512seedupdatecheckblocksDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem copySetup_checked :
    checkFragment seedUpdateCopySetupImage 0 seedUpdateCopySetup = true ∧
      (seedUpdateCopySetupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem copySetup_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateCopySetupImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateCopySetupImage m n := by
  apply sha512seedupdatecopysetupDecodeAtStarts m profile
  have indexes : List.range seedUpdateCopySetupImage.length = checkedSHA512SeedUpdateCopySetupStarts :=
    Option.some.inj sha512seedupdatecopysetupDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem copyGuard_checked :
    checkFragment seedCopyGuardImage 0 [seedCopyGuard] = true ∧
      (seedCopyGuardImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem copyGuard_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedCopyGuardImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedCopyGuardImage m n := by
  apply sha512seedcopyguardDecodeAtStarts m profile
  have indexes : List.range seedCopyGuardImage.length = checkedSHA512SeedCopyGuardStarts :=
    Option.some.inj sha512seedcopyguardDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem copyMove_checked :
    checkFragment seedCopyMoveImage 0 seedCopyMove = true ∧
      (seedCopyMoveImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem copyMove_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedCopyMoveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedCopyMoveImage m n := by
  apply sha512seedcopymoveDecodeAtStarts m profile
  have indexes : List.range seedCopyMoveImage.length = checkedSHA512SeedCopyMoveStarts :=
    Option.some.inj sha512seedcopymoveDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound


abbrev seedCopyAfterGuard (s : CPU) := seedCopyGuard.step s

structure SeedCopyPlacement (s : CPU) where
  guard : ∀ i : Fin 33, SegmentAccess seedCopyGuardImage [seedCopyGuard] (runSeedCopy s i.val)
    (seedCopyAfterGuard (runSeedCopy s i.val))
  byteMove : ∀ i : Fin 32, SegmentAccess seedCopyMoveImage seedCopyMove (seedCopyAfterGuard (runSeedCopy s i.val))
    (execute seedCopyMove (seedCopyAfterGuard (runSeedCopy s i.val)))

theorem move_then_jump (s : CPU) (n : Nat) :
    execute seedCopyMove (seedCopyAfterGuard (runSeedCopy s n)) = runSeedCopy s (n + 1) := by
  rw [runSeedCopy, show seedCopyCycle = [seedCopyGuard] ++ seedCopyMove from rfl, execute_append]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem seedCopyPrefix_sail (s : CPU) (n : Nat) (within : n ≤ 32) (place : SeedCopyPlacement s)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (runSeedCopy s n) ∧
      StateAgrees out (runSeedCopy s n) ∧ SystemRegistersAgree m out := by
  induction n with
  | zero => exact ⟨[], m, .nil _ _ _, view, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨pre, before, runPre, viewPre, sysPre⟩ := ih (by omega)
    obtain ⟨guard, next, runGuard, viewGuard, sysGuard⟩ :=
      segment_sail (place.guard ⟨n, by omega⟩) copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
        (board.of_system sysPre) viewPre
    have throughGuard := sysPre.trans sysGuard
    obtain ⟨move, out, runMove, viewMove, sysMove⟩ :=
      segment_sail (place.byteMove ⟨n, by omega⟩) copyMove_checked.1 copyMove_checked.2 copyMove_decode
        (board.of_system throughGuard) viewGuard
    rw [move_then_jump] at runMove viewMove
    exact ⟨pre ++ (guard ++ move), out, frozen_append runPre (frozen_append runGuard runMove),
      viewMove, throughGuard.trans sysMove⟩

structure SeedUpdatePlacement (s : CPU) where
  initial : SegmentAccess seedUpdateInitialImage seedUpdateInitial s (seedUpdateBeforeBlocks s)
  noBlocks : SegmentAccess seedUpdateCheckBlocksImage seedUpdateCheckBlocks (seedUpdateBeforeBlocks s)
    (seedUpdateBeforeCopySetup s)
  copySetup : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup (seedUpdateBeforeCopySetup s)
    (seedUpdateBeforeCopy s)
  copy : SeedCopyPlacement (seedUpdateBeforeCopy s)

attribute [local irreducible] seedCopyMove seedCopyGuard seedUpdateInitial seedUpdateCheckBlocks seedUpdateCopySetup

def seedUpdateExit (s : CPU) := seedCopyAfterGuard (runSeedCopy (seedUpdateBeforeCopy s) 32)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem seedUpdate_sail (s : CPU) (place : SeedUpdatePlacement s) {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (seedUpdateExit s) ∧
      StateAgrees out (seedUpdateExit s) ∧ SystemRegistersAgree m out := by
  obtain ⟨initial, first, initialPath, initialView, initialSys⟩ :=
    segment_sail place.initial initial_checked.1 initial_checked.2 initial_decode board view
  obtain ⟨gate, second, gatePath, gateView, gateSys⟩ :=
    segment_sail place.noBlocks checkBlocks_checked.1 checkBlocks_checked.2 checkBlocks_decode
      (board.of_system initialSys) initialView
  have throughGate := initialSys.trans gateSys
  obtain ⟨setup, third, setupPath, setupView, setupSys⟩ :=
    segment_sail place.copySetup copySetup_checked.1 copySetup_checked.2 copySetup_decode
      (board.of_system throughGate) gateView
  have throughSetup := throughGate.trans setupSys
  obtain ⟨copied, fourth, copyPath, copyView, copySys⟩ :=
    seedCopyPrefix_sail (seedUpdateBeforeCopy s) 32 (by decide) place.copy
      (board.of_system throughSetup) setupView
  have throughCopy := throughSetup.trans copySys
  obtain ⟨lastGuard, out, lastPath, lastView, lastSys⟩ :=
    segment_sail (place.copy.guard ⟨32, by decide⟩) copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
      (board.of_system throughCopy) copyView
  exact ⟨initial ++ (gate ++ (setup ++ (copied ++ lastGuard))), out,
    frozen_append initialPath (frozen_append gatePath (frozen_append setupPath
      (frozen_append copyPath lastPath))), lastView, throughCopy.trans lastSys⟩

set_option maxRecDepth 8192 in
theorem seedCopyPrefix_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (n : Nat) (within : n ≤ 32)
    (place : SeedCopyPlacement s) : ScopedSeedPhase scope s (runSeedCopy s n) := by
  induction n with
  | zero => exact .refl scope _
  | succ n ih =>
    have pre := ih (by omega)
    have guard := ScopedSeedPhase.segment (scope := scope) (place.guard ⟨n, by omega⟩)
      copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
    have move := ScopedSeedPhase.segment (scope := scope) (place.byteMove ⟨n, by omega⟩)
      copyMove_checked.1 copyMove_checked.2 copyMove_decode
    rw [move_then_jump] at move
    exact pre.trans (guard.trans move)

set_option maxRecDepth 8192 in
theorem seedUpdate_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedUpdatePlacement s) :
    ScopedSeedPhase scope s (seedUpdateExit s) := by
  have initial : ScopedSeedPhase scope s (seedUpdateBeforeBlocks s) :=
    ScopedSeedPhase.segment place.initial initial_checked.1 initial_checked.2 initial_decode
  have gate : ScopedSeedPhase scope (seedUpdateBeforeBlocks s) (seedUpdateBeforeCopySetup s) :=
    ScopedSeedPhase.segment place.noBlocks checkBlocks_checked.1 checkBlocks_checked.2 checkBlocks_decode
  have setup : ScopedSeedPhase scope (seedUpdateBeforeCopySetup s) (seedUpdateBeforeCopy s) :=
    ScopedSeedPhase.segment place.copySetup copySetup_checked.1 copySetup_checked.2 copySetup_decode
  have copied := seedCopyPrefix_borrowed (scope := scope) (seedUpdateBeforeCopy s) 32 (by decide) place.copy
  have done := ScopedSeedPhase.segment (scope := scope) (place.copy.guard ⟨32, by decide⟩)
    copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
  exact initial.trans (gate.trans (setup.trans (copied.trans done)))

end Crypto.SHA512Block.RISCV64
