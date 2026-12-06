import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedPrepare
import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512Block.RISCV64SeedLengthBranch
import Proofs.SHA512Block.RISCV64SeedFinalImages
import Proofs.SHA512Block.SailSHA512SeedFinalPrefixDecode
import Proofs.SHA512Block.SailSHA512SeedPadGuardDecode
import Proofs.SHA512Block.SailSHA512SeedPadBodyDecode
import Proofs.SHA512Block.SailSHA512SeedFinalChooseBlockDecode
import Proofs.SHA512Block.SailSHA512SeedLengthSetupDecode
import Proofs.SHA512Block.SailSHA512SeedLengthWriteBodyDecode
import Proofs.SHA512Block.SailSHA512SeedLengthReverseSetupDecode
import Proofs.SHA512Block.SailSHA512SeedLengthReverseCycleDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort

abbrev Part (image : List (Array UInt8)) (code : List Op) (s : CPU) :=
  SegmentAccess image code s (execute code s)

private theorem finalPrefix_checked :
    checkFragment seedFinalPrefixImage 0 seedFinalPrefix = true ∧
      (seedFinalPrefixImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem finalPrefix_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedFinalPrefixImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedFinalPrefixImage m n := by
  apply sha512seedfinalprefixDecodeAtStarts m profile
  have indexes : List.range seedFinalPrefixImage.length = checkedSHA512SeedFinalPrefixStarts :=
    Option.some.inj sha512seedfinalprefixDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem finalPrefix_phase (s : CPU) (ready : Part seedFinalPrefixImage seedFinalPrefix s) :
    SeedPhase s (execute seedFinalPrefix s) :=
  SeedPhase.segment ready finalPrefix_checked.1 finalPrefix_checked.2 finalPrefix_decode

private theorem padGuard_checked :
    checkFragment seedPadGuardImage 0 [seedPadGuard] = true ∧
      (seedPadGuardImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem padGuard_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedPadGuardImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedPadGuardImage m n := by
  apply sha512seedpadguardDecodeAtStarts m profile
  have indexes : List.range seedPadGuardImage.length = checkedSHA512SeedPadGuardStarts :=
    Option.some.inj sha512seedpadguardDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem padGuard_phase (s : CPU) (ready : Part seedPadGuardImage [seedPadGuard] s) :
    SeedPhase s (execute [seedPadGuard] s) :=
  SeedPhase.segment ready padGuard_checked.1 padGuard_checked.2 padGuard_decode

private theorem padBody_checked :
    checkFragment seedPadBodyImage 0 seedPadBody = true ∧
      (seedPadBodyImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem padBody_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedPadBodyImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedPadBodyImage m n := by
  apply sha512seedpadbodyDecodeAtStarts m profile
  have indexes : List.range seedPadBodyImage.length = checkedSHA512SeedPadBodyStarts :=
    Option.some.inj sha512seedpadbodyDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem padBody_phase (s : CPU) (ready : Part seedPadBodyImage seedPadBody s) :
    SeedPhase s (execute seedPadBody s) :=
  SeedPhase.segment ready padBody_checked.1 padBody_checked.2 padBody_decode

private theorem finalChooseBlock_checked :
    checkFragment seedFinalChooseBlockImage 0 seedFinalChooseBlock = true ∧
      (seedFinalChooseBlockImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem finalChooseBlock_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedFinalChooseBlockImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedFinalChooseBlockImage m n := by
  apply sha512seedfinalchooseblockDecodeAtStarts m profile
  have indexes : List.range seedFinalChooseBlockImage.length = checkedSHA512SeedFinalChooseBlockStarts :=
    Option.some.inj sha512seedfinalchooseblockDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem finalChooseBlock_phase (s : CPU) (ready : Part seedFinalChooseBlockImage seedFinalChooseBlock s) :
    SeedPhase s (execute seedFinalChooseBlock s) :=
  SeedPhase.segment ready finalChooseBlock_checked.1 finalChooseBlock_checked.2 finalChooseBlock_decode

private theorem lengthSetup_checked :
    checkFragment lengthSetupImage 0 lengthSetupCore = true ∧
      (lengthSetupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem lengthSetup_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < lengthSetupImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk lengthSetupImage m n := by
  apply sha512seedlengthsetupDecodeAtStarts m profile
  have indexes : List.range lengthSetupImage.length = checkedSHA512SeedLengthSetupStarts :=
    Option.some.inj sha512seedlengthsetupDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem lengthSetup_phase (s : CPU) (ready : Part lengthSetupImage lengthSetupCore s) :
    SeedPhase s (execute lengthSetupCore s) :=
  SeedPhase.segment ready lengthSetup_checked.1 lengthSetup_checked.2 lengthSetup_decode

private theorem lengthWriteBody_checked :
    checkFragment lengthWriteCoreImage 0 lengthWriteCore = true ∧
      (lengthWriteCoreImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem lengthWriteBody_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < lengthWriteCoreImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk lengthWriteCoreImage m n := by
  apply sha512seedlengthwritebodyDecodeAtStarts m profile
  have indexes : List.range lengthWriteCoreImage.length = checkedSHA512SeedLengthWriteBodyStarts :=
    Option.some.inj sha512seedlengthwritebodyDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem lengthWriteBody_phase (s : CPU) (ready : Part lengthWriteCoreImage lengthWriteCore s) :
    SeedPhase s (execute lengthWriteCore s) :=
  SeedPhase.segment ready lengthWriteBody_checked.1 lengthWriteBody_checked.2 lengthWriteBody_decode

private theorem lengthReverseSetup_checked :
    checkFragment lengthReverseSetupImage 0 lengthReverseSetup = true ∧
      (lengthReverseSetupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem lengthReverseSetup_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < lengthReverseSetupImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk lengthReverseSetupImage m n := by
  apply sha512seedlengthreversesetupDecodeAtStarts m profile
  have indexes : List.range lengthReverseSetupImage.length = checkedSHA512SeedLengthReverseSetupStarts :=
    Option.some.inj sha512seedlengthreversesetupDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem lengthReverseSetup_phase (s : CPU) (ready : Part lengthReverseSetupImage lengthReverseSetup s) :
    SeedPhase s (execute lengthReverseSetup s) :=
  SeedPhase.segment ready lengthReverseSetup_checked.1 lengthReverseSetup_checked.2 lengthReverseSetup_decode

private theorem lengthReverseCycle_checked :
    checkFragment lengthReverseCycleImage 0 lengthReverseCycle = true ∧
      (lengthReverseCycleImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem lengthReverseCycle_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < lengthReverseCycleImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk lengthReverseCycleImage m n := by
  apply sha512seedlengthreversecycleDecodeAtStarts m profile
  have indexes : List.range lengthReverseCycleImage.length = checkedSHA512SeedLengthReverseCycleStarts :=
    Option.some.inj sha512seedlengthreversecycleDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem lengthReverseCycle_phase (s : CPU) (ready : Part lengthReverseCycleImage lengthReverseCycle s) :
    SeedPhase s (execute lengthReverseCycle s) :=
  SeedPhase.segment ready lengthReverseCycle_checked.1 lengthReverseCycle_checked.2 lengthReverseCycle_decode


structure ZeroPadPlacement (s : CPU) where
  guard : ∀ i : Fin 96, Part seedPadGuardImage [seedPadGuard] (runSeedZeroPad s i.val)
  zero : ∀ i : Fin 95, Part seedPadBodyImage seedPadBody (seedPadGuard.step (runSeedZeroPad s i.val))

private theorem padGuard_state (s : CPU) : execute [seedPadGuard] s = seedPadGuard.step s := rfl

theorem padCycle_step (s : CPU) (n : Nat) :
    execute seedPadBody (seedPadGuard.step (runSeedZeroPad s n)) = runSeedZeroPad s (n + 1) := by
  rw [runSeedZeroPad, show seedPadCycle = [seedPadGuard] ++ seedPadBody by rfl, execute_append, padGuard_state]

theorem zeroPad_phase (s : CPU) (place : ZeroPadPlacement s) :
    SeedPhase s (seedPadGuard.step (runSeedZeroPad s 95)) := by
  refine (SeedPhase.loop 95 (runSeedZeroPad s) ?_).trans ?_
  · intro i
    have guard := padGuard_phase (runSeedZeroPad s i.val) (place.guard (i.castLE (by decide)))
    rw [padGuard_state] at guard
    have body := padBody_phase _ (place.zero i)
    rw [padCycle_step] at body
    exact guard.trans body
  · have last := padGuard_phase _ (place.guard ⟨95, by decide⟩)
    rw [padGuard_state] at last
    exact last

def lengthBranchReady (s : CPU) := execute lengthWriteCore s

structure LengthStorePlacement (s : CPU) where
  wrote : Part lengthWriteCoreImage lengthWriteCore s
  aligned : (lengthBranchReady s).pc.toNat % 2 = 0
  fetch : FetchPlacement (lengthBranchReady s).mem (lengthBranchReady s).pc
  loaded : ∀ j < lengthBranchParcel.size,
    (lengthBranchReady s).mem.read8 ((lengthBranchReady s).pc + BitVec.ofNat 64 j) =
      lengthBranchParcel[j]!.toBitVec

theorem lengthStore_shape (s : CPU) :
    lengthRun lengthStore s =
      (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step (lengthBranchReady s) := by
  unfold lengthBranchReady
  rw [lengthWriteCore_effect]
  rfl

theorem lengthStore_phase (s : CPU) (place : LengthStorePlacement s) : SeedPhase s (lengthRun lengthStore s) := by
  rw [lengthStore_shape]
  apply (lengthWriteBody_phase s place.wrote).trans
  intro m board view
  obtain ⟨out, path, next, kept⟩ :=
    lengthBranch_sail (lengthBranchReady s) place.aligned place.fetch board view place.loaded
  exact ⟨_, out, path, next, kept⟩

structure SeedFinalPlacement (s : CPU) where
  entry : Part seedFinalPrefixImage seedFinalPrefix s
  zeroes : ZeroPadPlacement (execute seedFinalPrefix s)
  short : Part seedFinalChooseBlockImage seedFinalChooseBlock (seedFinalEndZero s)
  length : Part lengthSetupImage lengthSetupCore (seedFinalChooseLength s)
  octets : ∀ i : Fin 8, LengthStorePlacement (runLengthStores (seedFinalLengthStart s) i.val)
  reverseSetup : Part lengthReverseSetupImage lengthReverseSetup (seedFinalLengthLittle s)
  reverse : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle
    (runLengthReverse (seedFinalReverseStart s) i.val)

private theorem finalLengthSetup_phase (s : CPU) (place : SeedFinalPlacement s) :
    SeedPhase (seedFinalChooseLength s) (seedFinalLengthStart s) := by
  unfold seedFinalLengthStart
  rw [← lengthSetupCore_effect]
  exact lengthSetup_phase _ place.length

private theorem finalLengthStore_phase (s : CPU) (place : SeedFinalPlacement s) :
    SeedPhase (seedFinalLengthStart s) (seedFinalLengthLittle s) :=
  SeedPhase.loop 8 (runLengthStores (seedFinalLengthStart s)) (fun i => lengthStore_phase _ (place.octets i))

private theorem finalReverse_phase (s : CPU) (place : SeedFinalPlacement s) :
    SeedPhase (seedFinalReverseStart s) (seedFinalPrepared s) :=
  SeedPhase.loop 4 (runLengthReverse (seedFinalReverseStart s))
    (fun i => lengthReverseCycle_phase _ (place.reverse i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalPrepare_sail (s : CPU) (place : SeedFinalPlacement s) :
    SeedPhase s (seedFinalPrepared s) := by
  have entry := finalPrefix_phase s place.entry
  have zeros : SeedPhase (execute seedFinalPrefix s) (seedFinalEndZero s) :=
    zeroPad_phase _ place.zeroes
  have choose : SeedPhase (seedFinalEndZero s) (seedFinalChooseLength s) :=
    finalChooseBlock_phase _ place.short
  have reversal : SeedPhase (seedFinalLengthLittle s) (seedFinalReverseStart s) :=
    lengthReverseSetup_phase _ place.reverseSetup
  exact entry.trans (zeros.trans (choose.trans ((finalLengthSetup_phase s place).trans
    ((finalLengthStore_phase s place).trans (reversal.trans (finalReverse_phase s place))))))

private theorem finalPrefix_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part seedFinalPrefixImage seedFinalPrefix s) :
    ScopedSeedPhase scope s (execute seedFinalPrefix s) :=
  ScopedSeedPhase.segment ready finalPrefix_checked.1 finalPrefix_checked.2 finalPrefix_decode

private theorem padGuard_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part seedPadGuardImage [seedPadGuard] s) :
    ScopedSeedPhase scope s (execute [seedPadGuard] s) :=
  ScopedSeedPhase.segment ready padGuard_checked.1 padGuard_checked.2 padGuard_decode

private theorem padBody_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part seedPadBodyImage seedPadBody s) :
    ScopedSeedPhase scope s (execute seedPadBody s) :=
  ScopedSeedPhase.segment ready padBody_checked.1 padBody_checked.2 padBody_decode

private theorem finalChooseBlock_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part seedFinalChooseBlockImage seedFinalChooseBlock s) :
    ScopedSeedPhase scope s (execute seedFinalChooseBlock s) :=
  ScopedSeedPhase.segment ready finalChooseBlock_checked.1 finalChooseBlock_checked.2 finalChooseBlock_decode

private theorem lengthSetup_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part lengthSetupImage lengthSetupCore s) :
    ScopedSeedPhase scope s (execute lengthSetupCore s) :=
  ScopedSeedPhase.segment ready lengthSetup_checked.1 lengthSetup_checked.2 lengthSetup_decode

private theorem lengthWriteBody_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part lengthWriteCoreImage lengthWriteCore s) :
    ScopedSeedPhase scope s (execute lengthWriteCore s) :=
  ScopedSeedPhase.segment ready lengthWriteBody_checked.1 lengthWriteBody_checked.2 lengthWriteBody_decode

private theorem lengthReverseSetup_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part lengthReverseSetupImage lengthReverseSetup s) :
    ScopedSeedPhase scope s (execute lengthReverseSetup s) :=
  ScopedSeedPhase.segment ready lengthReverseSetup_checked.1 lengthReverseSetup_checked.2 lengthReverseSetup_decode

private theorem lengthReverseCycle_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (ready : Part lengthReverseCycleImage lengthReverseCycle s) :
    ScopedSeedPhase scope s (execute lengthReverseCycle s) :=
  ScopedSeedPhase.segment ready lengthReverseCycle_checked.1 lengthReverseCycle_checked.2 lengthReverseCycle_decode

theorem zeroPad_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : ZeroPadPlacement s) :
    ScopedSeedPhase scope s (seedPadGuard.step (runSeedZeroPad s 95)) := by
  refine (ScopedSeedPhase.loop 95 (runSeedZeroPad s) ?_).trans ?_
  · intro i
    have guard := padGuard_borrowed (scope := scope) (runSeedZeroPad s i.val) (place.guard (i.castLE (by decide)))
    rw [padGuard_state] at guard
    have body := padBody_borrowed (scope := scope) _ (place.zero i)
    rw [padCycle_step] at body
    exact guard.trans body
  · have last := padGuard_borrowed (scope := scope) _ (place.guard ⟨95, by decide⟩)
    rw [padGuard_state] at last
    exact last

private theorem lengthStore_borrowed {scope : Crypto.Baseline.BorrowScope}
    (s : CPU) (place : LengthStorePlacement s) : ScopedSeedPhase scope s (lengthRun lengthStore s) := by
  rw [lengthStore_shape]
  exact (lengthWriteBody_borrowed s place.wrote).trans (lengthBranch_borrowed _ place.fetch place.loaded)

private theorem finalLengthSetup_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedFinalPlacement s) :
    ScopedSeedPhase scope (seedFinalChooseLength s) (seedFinalLengthStart s) := by
  unfold seedFinalLengthStart
  rw [← lengthSetupCore_effect]
  exact lengthSetup_borrowed _ place.length

private theorem finalLengthStore_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedFinalPlacement s) :
    ScopedSeedPhase scope (seedFinalLengthStart s) (seedFinalLengthLittle s) :=
  ScopedSeedPhase.loop 8 (runLengthStores (seedFinalLengthStart s)) (fun i => lengthStore_borrowed _ (place.octets i))

private theorem finalReverse_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedFinalPlacement s) :
    ScopedSeedPhase scope (seedFinalReverseStart s) (seedFinalPrepared s) :=
  ScopedSeedPhase.loop 4 (runLengthReverse (seedFinalReverseStart s))
    (fun i => lengthReverseCycle_borrowed _ (place.reverse i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalPrepare_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedFinalPlacement s) :
    ScopedSeedPhase scope s (seedFinalPrepared s) := by
  have entry := finalPrefix_borrowed (scope := scope) s place.entry
  have zeros : ScopedSeedPhase scope (execute seedFinalPrefix s) (seedFinalEndZero s) :=
    zeroPad_borrowed _ place.zeroes
  have choose : ScopedSeedPhase scope (seedFinalEndZero s) (seedFinalChooseLength s) :=
    finalChooseBlock_borrowed _ place.short
  have reversal : ScopedSeedPhase scope (seedFinalLengthLittle s) (seedFinalReverseStart s) :=
    lengthReverseSetup_borrowed _ place.reverseSetup
  exact entry.trans (zeros.trans (choose.trans ((finalLengthSetup_borrowed s place).trans
    ((finalLengthStore_borrowed s place).trans (reversal.trans (finalReverse_borrowed s place))))))

end Crypto.SHA512Block.RISCV64
