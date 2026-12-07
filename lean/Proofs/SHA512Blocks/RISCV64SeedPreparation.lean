import Proofs.SHA512Blocks.RISCV64FinalHandoff
import Proofs.SHA512Block.RISCV64SeedFinalSail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

def chooseShortCode : List Crypto.Poly1305.RISCV64.Op :=
  seedFinalChooseBlockAt 38#64

def chooseShortImage := (final.drop 29).take 4

theorem chooseShort_checked :
    checkFragment chooseShortImage 0 chooseShortCode = true ∧
      (chooseShortImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem chooseShort_bound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < chooseShortImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk chooseShortImage s i := by
  have size : chooseShortImage.length = 4 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · sail_decode32 (0x04043283#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk chooseShortImage[i]!) 0)
  · sail_decode32 (0x07f2f293#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk chooseShortImage[i]!) 1)
  · sail_decode32 (0x07000313#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk chooseShortImage[i]!) 2)
  · sail_decode32 (0x0262e363#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk chooseShortImage[i]!) 3)

theorem seedFinalParcels :
    (final.drop 14 |>.take 10) = seedFinalPrefixImage ∧
      (final.drop 24 |>.take 1) = seedPadGuardImage ∧
      (final.drop 25 |>.take 4) = seedPadBodyImage ∧
      (final.drop 45 |>.take 5) = lengthSetupImage ∧
      (final.drop 50 |>.take 6) = lengthWriteCoreImage ∧
      final[56]! = lengthBranchParcel ∧
      (final.drop 57 |>.take 2) = lengthReverseSetupImage ∧
      (final.drop 59 |>.take 15) = lengthReverseCycleImage := by decide +kernel

def chooseShortDone (s : CPU) := execute chooseShortCode (seedFinalEndZero s)
def lengthStart (s : CPU) := lengthRun lengthSetup (chooseShortDone s)
def lengthDone (s : CPU) := runLengthStores (lengthStart s) 8
def reverseStart (s : CPU) := execute lengthReverseSetup (lengthDone s)
def preparedSeed (s : CPU) := runLengthReverse (reverseStart s) 4

structure FixedSeedPreparation (s : CPU) where
  entry : Part seedFinalPrefixImage seedFinalPrefix s
  padding : ZeroPadPlacement (execute seedFinalPrefix s)
  choose : Part chooseShortImage chooseShortCode (seedFinalEndZero s)
  length : Part lengthSetupImage lengthSetupCore (chooseShortDone s)
  octets : ∀ i : Fin 8, LengthStorePlacement (runLengthStores (lengthStart s) i.val)
  reverseSetup : Part lengthReverseSetupImage lengthReverseSetup (lengthDone s)
  reversal : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle
    (runLengthReverse (reverseStart s) i.val)

set_option maxRecDepth 8192 in
theorem fixedPreparation_sail (s : CPU) (inv : FixedSeedPreparation s) : SeedPhase s (preparedSeed s) := by
  have front := finalPrefix_phase s inv.entry
  have padding : SeedPhase (execute seedFinalPrefix s) (seedFinalEndZero s) := zeroPad_phase _ inv.padding
  have choose : SeedPhase (seedFinalEndZero s) (chooseShortDone s) :=
    SeedPhase.segment inv.choose chooseShort_checked.1 chooseShort_checked.2 chooseShort_bound
  have length : SeedPhase (chooseShortDone s) (lengthStart s) := by
    unfold lengthStart
    rw [← lengthSetupCore_effect]
    exact lengthSetup_phase _ inv.length
  have write : SeedPhase (lengthStart s) (lengthDone s) :=
    SeedPhase.loop 8 (runLengthStores (lengthStart s)) (fun i => lengthStore_phase _ (inv.octets i))
  have setup : SeedPhase (lengthDone s) (reverseStart s) := lengthReverseSetup_phase _ inv.reverseSetup
  have reverse : SeedPhase (reverseStart s) (preparedSeed s) :=
    SeedPhase.loop 4 (runLengthReverse (reverseStart s)) (fun i => lengthReverseCycle_phase _ (inv.reversal i))
  exact front.trans (padding.trans (choose.trans (length.trans (write.trans (setup.trans reverse)))))

set_option maxRecDepth 8192 in
theorem fixedPreparation_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (inv : FixedSeedPreparation s) : ScopedSeedPhase scope s (preparedSeed s) := by
  have front := finalPrefix_borrowed (scope := scope) s inv.entry
  have padding : ScopedSeedPhase scope (execute seedFinalPrefix s) (seedFinalEndZero s) := zeroPad_borrowed _ inv.padding
  have choose : ScopedSeedPhase scope (seedFinalEndZero s) (chooseShortDone s) :=
    ScopedSeedPhase.segment inv.choose chooseShort_checked.1 chooseShort_checked.2 chooseShort_bound
  have length : ScopedSeedPhase scope (chooseShortDone s) (lengthStart s) := by
    unfold lengthStart
    rw [← lengthSetupCore_effect]
    exact lengthSetup_borrowed _ inv.length
  have write : ScopedSeedPhase scope (lengthStart s) (lengthDone s) :=
    ScopedSeedPhase.loop 8 (runLengthStores (lengthStart s)) (fun i => lengthStore_borrowed _ (inv.octets i))
  have setup : ScopedSeedPhase scope (lengthDone s) (reverseStart s) := lengthReverseSetup_borrowed _ inv.reverseSetup
  have reverse : ScopedSeedPhase scope (reverseStart s) (preparedSeed s) :=
    ScopedSeedPhase.loop 4 (runLengthReverse (reverseStart s)) (fun i => lengthReverseCycle_borrowed _ (inv.reversal i))
  exact front.trans (padding.trans (choose.trans (length.trans (write.trans (setup.trans reverse)))))

theorem prepared_reference (s : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (copied : SeedPrefixAvailable s seed) :
    PreparedSeed s (preparedSeed s) seed 198#64 :=
  seedFinalPrepared_effect_at s seed count copied 38#64

end Crypto.SHA512Blocks.RISCV64.Caller
