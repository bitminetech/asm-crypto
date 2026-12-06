import Proofs.Ed25519PublicKey.RISCV64CallerSHAZeroPad

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure SHALengthPrelude (base : Addr) (s : CPU) where
  chosen : Part seedFinalChooseBlockImage seedFinalChooseBlock (seedFinalEndZero s)
  setup : Part lengthSetupImage lengthSetupCore (seedFinalChooseLength s)
  text : CallerText image base 310 (seedFinalLengthStart s)
  shape : LengthSetupView (seedFinalChooseLength s) (seedFinalLengthStart s)

private theorem chooseEvents (s : CPU) :
    dataEvents seedFinalChooseBlock s = [.read (s.reg 8#5 + 64#64) .double] := rfl

private theorem setupEvents (s : CPU) :
    dataEvents lengthSetupCore s = [.read (s.reg 8#5 + 64#64) .double] := rfl

private theorem lengthSetup_executed (s : CPU) :
    seedFinalLengthStart s = execute lengthSetupCore (seedFinalChooseLength s) := rfl

private theorem finalGate_exec (s : CPU) :
    seedFinalEndZero s = execute [seedPadGuard] (afterSeedZeroPad s) :=
  padGuard_exec (afterSeedZeroPad s)

private theorem finalChoose_exec (s : CPU) :
    seedFinalChooseLength s = execute seedFinalChooseBlock (seedFinalEndZero s) := rfl

private theorem finalGate_open (s : CPU) (index : (afterSeedZeroPad s).reg 5#5 = 128#64)
    (limit : (afterSeedZeroPad s).reg 28#5 = 128#64) :
    seedFinalEndZero s = (afterSeedZeroPad s).advance 16 := seedPadGuard_done _ index limit

attribute [local irreducible] runSeedZeroPad afterSeedZeroPad seedFinalEndZero seedFinalChooseLength lengthRun

set_option maxRecDepth 8192 in
private theorem paddedText {base : Addr} {s : CPU} (padding : SHAZeroPadMemory base (execute seedFinalPrefix s)) :
    CallerText image base 310 (seedFinalEndZero s) := by
  have pad := seedZeroPad_fromMemory padding
  have last : CallerText image base 310 (runSeedZeroPad (execute seedFinalPrefix s) 95) :=
    seedZeroPad_keepsText padding 95 (by decide)
  have native : afterSeedZeroPad s = runSeedZeroPad (execute seedFinalPrefix s) 95 := by
    unfold afterSeedZeroPad
    rfl
  have final := last.segment (pad.guard ⟨95, by decide⟩) (by decide +kernel) rfl
  have evaluated := (finalGate_exec s).trans (congrArg (execute [seedPadGuard]) native)
  exact evaluated.symm ▸ final

set_option maxRecDepth 8192 in
theorem seedLengthPrelude_fromMemory {base : Addr} {s : CPU} (seed : Vector UInt8 32)
    (entry : SHAFinalPrefixMemory base s)
    (padding : SHAZeroPadMemory base (execute seedFinalPrefix s))
    (copied : SeedPrefixAvailable s seed)
    (read : (Access.read ((seedFinalEndZero s).reg 8#5 + 64#64) .double).permitted (seedFinalEndZero s).mem = true)
    (ram : RAMWindow ((seedFinalEndZero s).reg 8#5 + 64#64) 8) : SHALengthPrelude base s := by
  let gate := seedFinalEndZero s
  let chosen := seedFinalChooseLength s
  have zero := zeroPad_exact s seed entry.count copied
  have opened : gate = (afterSeedZeroPad s).advance 16 := finalGate_open s zero.index zero.limit
  have text := paddedText (s := s) padding
  have gatePC : gate.pc = base + 78#64 := by
    rw [opened, Crypto.RISCV64.pc_advance, zero.pc, entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have gateEven : gate.pc.toNat % 2 = 0 := by
    rw [opened, Crypto.RISCV64.pc_advance, zero.pc]
    exact forwardEven _ 16 (forwardEven _ 34 entry.even (by decide)) (by decide)
  have split : image.take 29 ++ seedFinalChooseBlockImage ++ image.drop 33 = image := by decide +kernel
  have path : Part seedFinalChooseBlockImage seedFinalChooseBlock gate :=
    segmentFromLoadedText base (image.take 29) seedFinalChooseBlockImage (image.drop 33)
      seedFinalChooseBlock gatePC gateEven (by rw [split]; exact text.loaded) 310 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by intro a h; rw [chooseEvents, List.mem_singleton] at h; subst a; exact read)
      (by intro a h; rw [chooseEvents, List.mem_singleton] at h; subst a; exact ram)
  have view := finalChooseView s seed entry.count zero
  have chosenText : CallerText image base 310 chosen := by
    have eq : chosen = execute seedFinalChooseBlock gate := finalChoose_exec s
    rw [eq]
    exact text.segment path (by decide +kernel) rfl
  have chosenPC : chosen.pc = base + 124#64 := by
    rw [show chosen.pc = _ from view.1.1, gatePC, BitVec.add_assoc]
    rfl
  have chosenEven : chosen.pc.toNat % 2 = 0 := by
    rw [show chosen.pc = _ from view.1.1]
    exact forwardEven _ 46 gateEven (by decide)
  have setupSplit : image.take 43 ++ lengthSetupImage ++ image.drop 48 = image := by decide +kernel
  have length : Part lengthSetupImage lengthSetupCore chosen :=
    segmentFromLoadedText base (image.take 43) lengthSetupImage (image.drop 48) lengthSetupCore
      chosenPC chosenEven (by rw [setupSplit]; exact chosenText.loaded) 310 chosenText.ram chosenText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by intro a h; rw [setupEvents, List.mem_singleton] at h; subst a;
          rw [show chosen.reg 8#5 = _ from view.1.2.2.1, show chosen.mem = _ from view.1.2.1]; exact read)
      (by intro a h; rw [setupEvents, List.mem_singleton] at h; subst a;
          rw [show chosen.reg 8#5 = _ from view.1.2.2.1]; exact ram)
  exact ⟨path, length, (lengthSetup_executed s).symm ▸ chosenText.segment length (by decide +kernel) rfl,
    lengthSetup_effect chosen view.2⟩

end Crypto.Ed25519.PublicKey.RISCV64
