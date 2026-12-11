import Proofs.Ed25519PointEncode.ARM64FieldArguments
import Proofs.Ed25519FePow.ARM64FreshABI
import Proofs.Poly1305.ARM64LinkedABI

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.Poly1305.ARM64 (NativeABIFields platformRegister)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)

private def keep18 (i : Nat) := i == 18

theorem platformCompose {s t out : State} (first : NativeABIFields s t)
    (last : NativeABIFields t out) : NativeABIFields s out :=
  ⟨last.platform.trans first.platform, last.vectors.trans first.vectors,
    last.fpsr.trans first.fpsr, last.tls.trans first.tls⟩

theorem platformFromABI {s out : State} (abi : ModeledCPUABI s out) : NativeABIFields s out :=
  ⟨abi.x18_to_x30 ⟨18, by decide⟩ (by decide), abi.vectors, abi.fpsr, abi.threadPointer⟩

theorem platformStraightLine (code : List Instr) (s : State)
    (checked : code.all (preservesRegisters keep18) = true) : NativeABIFields s (runDecoded code s) := by
  have frame := decoded_register_frame keep18 code s checked
  exact ⟨frame.regs 18#5 (by decide), frame.vectors, frame.fpsr, frame.threadPointer⟩

private theorem branchPlatform (s : State) (displacement : Word) :
    NativeABIFields s (linkedBranch s displacement) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem powerEntryPlatform (s : State) : NativeABIFields s (powerEntry s) := by
  apply platformCompose (t := saved s)
  · exact platformStraightLine prologue s (by decide +kernel)
  apply platformCompose (t := runDecoded powerArgs (saved s))
  · exact platformStraightLine powerArgs _ (by decide +kernel)
  exact branchPlatform _ _

theorem fieldEntryPlatform (stage : FieldStage) (s : State) : NativeABIFields s (stage.enter s) := by
  apply platformCompose (t := runDecoded stage.args s)
  · exact platformStraightLine stage.args s (by cases stage <;> decide +kernel)
  exact branchPlatform _ _

theorem storeAndReturnPlatform (s : State) :
    NativeABIFields s (runDecoded epilogue (runDecoded storeResult s)) :=
  platformCompose (platformStraightLine storeResult s (by decide +kernel))
    (platformStraightLine epilogue _ (by decide +kernel))

end Crypto.Ed25519.PointEncode.ARM64
