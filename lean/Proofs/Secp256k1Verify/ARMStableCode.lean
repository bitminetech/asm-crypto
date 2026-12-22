import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Verify.ARMScalarEntry

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (Memory Program)
open Crypto.ARM64.Imported (codeLoaded_iff)

def CodeClear (sp : BitVec 64) (depth : Nat) (image : Program) :=
  ClearRange sp depth image.base image.code.length

theorem stable_code {sp depth m n image} (h : Stable m n sp depth)
    (away : CodeClear sp depth image) (start : image.CodeLoaded m) : image.CodeLoaded n := by
  obtain ⟨al,hi,code⟩ := codeLoaded_iff.mp start
  apply codeLoaded_iff.mpr
  refine ⟨al,hi,?_⟩
  intro i inside
  have cell := h.range away i inside
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,cell] using code i inside

end Crypto.Secp256k1.Verify.ARM64
