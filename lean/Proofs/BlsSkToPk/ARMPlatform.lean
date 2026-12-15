import Proofs.BlsSkToPk.ARMDelivered
import Proofs.BlsG1Compress.ARMPlatform

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsG1Compress.ARM64 (Platform)
set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

theorem child_platform (c : Child) (s : State) : Platform s (c.entered s) := by
  unfold Child.entered callAt
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i kept
  have idx : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst i
  exact Crypto.BlsFpCanonical.ARM64.StandardCall.branch_reg _ _ _ _ (by decide)

theorem decision_platform (base : Address) (s : State) : Platform s (decided base s) := by
  have a : Platform s (runDecoded capture s) := decoded_register_frame _ _ _ (by decide +kernel)
  have b : Platform s (launch base s) := a.trans (child_platform .secret _)
  have keep (ok : Bool) (u : State) : Platform u (runDecoded (BlsSecretKey.ARM64.path ok) u) :=
    decoded_register_frame _ _ _ (by cases ok <;> decide +kernel)
  have c : Platform s (parsedState base s) := b.trans (keep (accepted (key (launch base s))) _)
  exact c.trans (show Platform _ (runDecoded gate (parsedState base s)) from
    decoded_register_frame _ _ _ (by decide +kernel))

theorem prepare_platform (s : State) : Platform s (prepared s) := by
  have a : Platform s (runDecoded generatorSetup s) := decoded_register_frame _ _ _ (by decide +kernel)
  have b : Platform s (generatorDone s) := a.trans (show Platform _ (runDecoded generatorCopy _) from
    decoded_register_frame _ _ _ (by decide +kernel))
  have c : Platform s (runDecoded oneSetup (generatorDone s)) := b.trans
    (decoded_register_frame _ _ _ (by decide +kernel))
  have d : Platform s (oneDone (generatorDone s)) := c.trans (show Platform _ (runDecoded oneCopy _) from
    decoded_register_frame _ _ _ (by decide +kernel))
  exact d.trans (show Platform _ (runDecoded mulArgs _) from decoded_register_frame _ _ _ (by decide +kernel))

theorem launch_platform (base : Address) (s : State) : Platform s (mulEntry base s) :=
  ((decision_platform base s).trans (prepare_platform _)).trans (child_platform .multiply _)

theorem compression_platform (s : State) : Platform s (compressEntry s) := by
  have a : Platform s (runDecoded compressArgs s) := decoded_register_frame _ _ _ (by decide +kernel)
  exact a.trans (child_platform .compress _)

theorem success_platform (s : State) : Platform s (runDecoded success s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem restore_platform (s : State) : Platform s (returned s) := by
  unfold returned
  exact decoded_register_frame _ _ _ (by decide +kernel)

end Crypto.BlsSkToPk.ARM64
