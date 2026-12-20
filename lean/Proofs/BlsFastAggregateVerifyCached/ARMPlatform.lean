import Proofs.BlsFastAggregateVerifyCached.ARMPublishEffect
import Proofs.BlsG2Uncompress.ARMPlatformPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG2Uncompress.ARM64 (Platform keepsPlatform frame_checked)

theorem preserved {ops : List Instr} (h : ops.all keepsPlatform = true) (s : State) :
    Platform s (runDecoded ops s) := by
  induction ops generalizing s with
  | nil => exact RegisterFrame.refl _ _
  | cons i ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact RegisterFrame.trans (frame_checked _ i h.1) (ih h.2 _)

theorem commit_platform (s : State) : Platform s (commit s) := by
  have a : Platform s (afterBranch s) := preserved (ops := branch) (by decide +kernel) _
  have b : Platform s (beforeKey s) := by
    unfold beforeKey
    split
    · exact RegisterFrame.trans a (preserved (ops := copyPoint) (by decide +kernel) _)
    · exact a
  exact RegisterFrame.trans b (preserved (ops := storeEntry) (by decide +kernel) _)

#print axioms preserved
#print axioms commit_platform

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
