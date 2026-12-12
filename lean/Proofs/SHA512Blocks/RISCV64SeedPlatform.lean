import Proofs.SHA512Blocks.RISCV64WrapperPath
import Proofs.SHA512Blocks.RISCV64Platform
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute callerEnter callerLeave execute_keeps_register)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller

private theorem staticPlatform (code : List Op) (s : CPU) (r : Reg)
    (platform : r = 3#5 ∨ r = 4#5)
    (gp : code.all (fun i => !(i.target == some 3#5)) = true)
    (tp : code.all (fun i => !(i.target == some 4#5)) = true) :
    (execute code s).reg r = s.reg r := by
  rcases platform with rfl | rfl
  · exact execute_keeps_register code s _ gp
  · exact execute_keeps_register code s _ tp

local macro "platformStep " p:term : tactic =>
  `(tactic| refine (staticPlatform _ _ _ $p (by decide +kernel) (by decide +kernel)).trans ?_)

private theorem lengthPlatform (code : List LengthOp) (s : CPU) (r : Reg)
    (platform : r = 3#5 ∨ r = 4#5)
    (gp : ∀ op ∈ code, Crypto.AES128CTR.RISCV64.Op.registerTarget op ≠ some 3#5)
    (tp : ∀ op ∈ code, Crypto.AES128CTR.RISCV64.Op.registerTarget op ≠ some 4#5) :
    (lengthRun code s).reg r = s.reg r := by
  rcases platform with rfl | rfl
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register code s _ gp
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register code s _ tp

private theorem copyPlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (runSeedCopy s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runSeedCopy]
    platformStep platform
    exact ih

private theorem padPlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (runSeedZeroPad s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runSeedZeroPad]
    platformStep platform
    exact ih

private theorem lengthStorePlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (runLengthStores s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runLengthStores]
    exact (lengthPlatform lengthStore _ r platform (by decide +kernel) (by decide +kernel)).trans ih

private theorem lengthReversePlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (runLengthReverse s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runLengthReverse]
    platformStep platform
    exact ih

private theorem wordPlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (digestWordRun s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digestWordRun]
    platformStep platform
    exact ih

private theorem digestPlatform (s : CPU) (n : Nat) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (emitDigest s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [emitDigest, emitDigestWord]
    platformStep platform
    refine (wordPlatform _ _ r platform).trans ?_
    platformStep platform
    exact ih

set_option maxRecDepth 8192 in
private theorem updatePlatform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (arbitraryUpdated s 32).reg r = s.reg r := by
  have gate : (gated (updateEntry s)).reg r = s.reg r := by
    unfold gated described seedUpdateEntered updateEntry initialized initEntry wrapperEntered Crypto.SHA512.RISCV64.rvRun
    platformStep platform
    platformStep platform
    platformStep platform
    platformStep platform
    platformStep platform
    platformStep platform
    platformStep platform
    rfl
  have blocks : (afterBlocks (updateEntry s)).reg r = s.reg r := by
    unfold afterBlocks
    split
    · exact gate
    · rw [Crypto.SHA512Blocks.RISCV64.returned_platformRegisters _ _ _ platform]
      unfold fullEntry directEntry fullPrepared
      platformStep platform
      platformStep platform
      exact gate
  unfold arbitraryUpdated tailReturned tailStatus tailEnd seedCopyAfterGuard tailStart
  platformStep platform
  platformStep platform
  rw [show ∀ t : CPU, seedCopyGuard.step t = execute [seedCopyGuard] t from fun _ => rfl]
  platformStep platform
  refine (copyPlatform _ _ r platform).trans ?_
  platformStep platform
  exact blocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 180000 in
theorem seed32Platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (arbitraryDone s 32).reg r = s.reg r := by
  unfold arbitraryDone arbitraryClosing arbitraryFinalized finalDone finalClosingAny emitted emitFinal lastReturned lastEntry lastBuffers
  platformStep platform
  platformStep platform
  platformStep platform
  platformStep platform
  refine (digestPlatform _ _ r platform).trans ?_
  platformStep platform
  rw [Crypto.SHA512Blocks.RISCV64.returned_platformRegisters _ _ _ platform]
  platformStep platform
  platformStep platform
  unfold sealedLength endianStart encodeDone encodeStart
  refine (lengthReversePlatform _ _ r platform).trans ?_
  platformStep platform
  refine (lengthStorePlatform _ _ r platform).trans ?_
  rw [← lengthSetupCore_effect]
  platformStep platform
  unfold lengthSite
  rw [if_pos (by decide : 32 % 128 < 112)]
  unfold selected paddedState
  platformStep platform
  rw [← padGuard_state]
  platformStep platform
  refine (padPlatform _ _ r platform).trans ?_
  unfold seedFinalizeEntered arbitraryFinalEntry
  platformStep platform
  platformStep platform
  platformStep platform
  exact updatePlatform s r platform

end Crypto.SHA512Blocks.RISCV64.Caller
