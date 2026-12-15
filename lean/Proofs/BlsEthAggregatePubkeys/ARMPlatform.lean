import Proofs.BlsEthAggregatePubkeys.ARMDelivered
import Proofs.BlsG1Compress.ARMPlatform

namespace Crypto.BlsEthAggregatePubkeys.ARM64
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

theorem launch_platform (base : Address) (s : State) : Platform s (launch base s) := by
  have a : Platform s (runDecoded capture s) := decoded_register_frame _ _ _ (by decide +kernel)
  exact a.trans (child_platform .aggregate _)

theorem gate_platform (s : State) : Platform s (runDecoded gate s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem compression_platform (s : State) : Platform s (compressEntry s) := by
  have a : Platform s (runDecoded compressArgs s) := decoded_register_frame _ _ _ (by decide +kernel)
  exact a.trans (child_platform .compress _)

theorem success_platform (s : State) : Platform s (runDecoded success s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem restore_platform (s : State) : Platform s (returned s) := by
  unfold returned
  exact decoded_register_frame _ _ _ (by decide +kernel)

end Crypto.BlsEthAggregatePubkeys.ARM64
