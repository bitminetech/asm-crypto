import Proofs.BlsFpPow.RISCVStandardAccumulatorArgs
import Proofs.BlsFpPow.RISCVStandardImages
import Proofs.BlsFpPow.RISCVStandardProductStage

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (byteLength)

theorem lead_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 226) (images : Images base s) :
    Serial base s (observations leadingArgs s) (execute leadingArgs s) :=
  checked_fragment accumulator_layout.2.1 images.wrapper images.wrapPlacement
    (fetch_linear c leadingArgs 226 s pc (by decide) (by decide +kernel) images.wrapPlacement leading_linear)

theorem skip_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 224) (images : Images base s) :
    Serial base s [skipRounds.accesses s] (skipRounds.step s) :=
  Serial.single accumulator_layout.1 pc images.wrapper images.wrapPlacement
    (fetch_one c pc (by decide) (by decide +kernel) images.wrapPlacement skip_fetch)

theorem multiply_args_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 340) (images : Images base s) :
    Serial base s (observations multiplyArgs s) (execute multiplyArgs s) :=
  checked_fragment accumulator_layout.2.2.1 images.wrapper images.wrapPlacement
    (fetch_linear c multiplyArgs 340 s pc (by decide) (by decide +kernel) images.wrapPlacement multiply_linear)

theorem output_args_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 396) (images : Images base s) :
    Serial base s (observations outputArgs s) (execute outputArgs s) :=
  checked_fragment accumulator_layout.2.2.2.1 images.wrapper images.wrapPlacement
    (fetch_linear c outputArgs 396 s pc (by decide) (by decide +kernel) images.wrapPlacement output_linear)

set_option maxRecDepth 16000 in
private theorem square_position (site : SquareSite) :
    squareOffset site % 2 = 0 ∧ squareOffset site + ((squareArgs site).map Op.width).sum ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  have all : ∀ site : SquareSite, squareOffset site % 2 = 0 ∧
      squareOffset site + ((squareArgs site).map Op.width).sum ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by decide +kernel
  exact all site

theorem square_args_path {base : Addr} (c : Invocation base) {s : CPU} (site : SquareSite)
    (pc : s.pc = base + BitVec.ofNat 64 (squareOffset site)) (images : Images base s) :
    Serial base s (observations (squareArgs site) s) (execute (squareArgs site) s) := by
  obtain ⟨even, fits⟩ := square_position site
  exact checked_fragment (accumulator_layout.2.2.2.2 site).1 images.wrapper images.wrapPlacement
    (fetch_linear c (squareArgs site) (squareOffset site) s pc even fits images.wrapPlacement (square_linear site))

end Crypto.BlsFpPow.RISCV64.Standard
