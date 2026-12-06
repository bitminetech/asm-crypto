import Proofs.KzgChallenge.ARMPrepare
import Proofs.KzgChallenge.ARMFragments
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def keepPlatformRegister (r : Nat) : Bool := r == 18

theorem wrapper_fragment_platform (f : Fragment) (s : State) :
    RegisterFrame keepPlatformRegister s (runDecoded f.instructions s) := by
  apply decoded_register_frame
  cases f <;> decide +kernel

theorem copy_platform (s : State) (n : Nat) :
    RegisterFrame keepPlatformRegister s (copyBlocks s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    exact ih.trans (decoded_register_frame keepPlatformRegister copyBlobBlock (copyBlocks s n) (by decide +kernel))

theorem call_platform (image : Image) (base : Word) (site : CallSite) (s : State) :
    RegisterFrame keepPlatformRegister s (called image base site s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r held
  have reg : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp held)
  subst r
  simp [called, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr]

theorem abi_platform (s out : State) (abi : ModeledCPUABI s out) :
    RegisterFrame keepPlatformRegister s out := by
  refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
  intro r held
  have reg : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp held)
  subst r
  exact congrFun abi.nonvolatile ⟨0, by decide⟩

end Crypto.Kzg.Challenge.ARM64
