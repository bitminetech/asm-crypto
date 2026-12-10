import Proofs.BlsG1Mul.RISCVStandardCodeState

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions doubleBase addBase
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem images_public (a b : CPU) (pc : a.pc = b.pc) : imagesAt a = imagesAt b := by
  unfold imagesAt
  congr 1
  funext r
  cases r with
  | main => exact pc
  | add r => cases r <;> simp [Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
  | double r => cases r <;> simp [Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]

theorem code_public (a b s : CPU) (pc : a.pc = b.pc) : CodeState a s ↔ CodeState b s := by
  have images := images_public a b pc
  have da : doubleAnchor a s = doubleAnchor b s := by simp [doubleAnchor, pc]
  have ad : addAnchor a s = addAnchor b s := by simp [addAnchor, pc]
  constructor <;> intro code
  · exact ⟨by simpa only [images] using code.loaded,
      ⟨by simpa only [images] using code.grants.executable, by simpa only [images] using code.grants.even⟩,
      by simpa only [da] using code.double, by simpa only [ad] using code.add⟩
  · exact ⟨by simpa only [← images] using code.loaded,
      ⟨by simpa only [← images] using code.grants.executable, by simpa only [← images] using code.grants.even⟩,
      by simpa only [← da] using code.double, by simpa only [← ad] using code.add⟩

#print axioms images_public
#print axioms code_public
end Crypto.BlsG1Mul.Standard.RISCV64
