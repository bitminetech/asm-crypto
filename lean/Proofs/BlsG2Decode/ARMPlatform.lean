import Proofs.BlsG2Decode.ARMCode
import Proofs.BlsG2MulNegX.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Decode.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG2MulNegX.ARM64 (Platform keepPlatform jump_frame)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

theorem capture_platform (s : State) : Platform s (execute parserCall (runDecoded capture s)) :=
  (decoded_register_frame keepPlatform capture s (by decide +kernel)).trans (jump_frame _ _)

theorem subgroup_platform (s : State) : Platform s (execute subgroupCall (runDecoded subgroupArgs s)) :=
  (decoded_register_frame keepPlatform subgroupArgs s (by decide +kernel)).trans (jump_frame _ _)

theorem copy_platform (s : State) : Platform s (runDecoded pointCopy s) :=
  decoded_register_frame keepPlatform pointCopy s (by decide +kernel)

theorem flag_platform (s : State) : Platform s (runDecoded predicateLoad s) :=
  decoded_register_frame keepPlatform predicateLoad s (by decide +kernel)

theorem pc_platform (s : State) (pc : BitVec 64) : Platform s (s.setPC pc) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem return_ok_platform (s : State) : Platform s (runDecoded (finish 0) s) :=
  decoded_register_frame keepPlatform (finish 0) s (by decide +kernel)

theorem return_error_platform (s : State) : Platform s (runDecoded (finish 10) s) :=
  decoded_register_frame keepPlatform (finish 10) s (by decide +kernel)

#print axioms capture_platform
#print axioms subgroup_platform
#print axioms copy_platform
#print axioms flag_platform
#print axioms pc_platform
#print axioms return_ok_platform
#print axioms return_error_platform

end Crypto.BlsG2Decode.ARM64
