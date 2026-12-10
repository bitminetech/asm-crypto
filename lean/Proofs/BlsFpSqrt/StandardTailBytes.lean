import Models.BlsFpSqrtImage
import Models.BlsFpSqrtStandardImage
import Models.BlsFpSqrtStandardADXImage

namespace Crypto.BlsFpSqrt.Standard

private def region (code : List (Array UInt8)) (first : Nat) : List (Array UInt8) :=
  let indexed := code.foldl (fun (pc, out) instruction =>
    (pc + instruction.size, out ++ [(pc, instruction)])) (0, [])
  (indexed.2.filter fun (pc, _) => first ≤ pc).map Prod.snd

/-- After the multiplication call, the comparison and both return paths are
    byte-for-byte the previously analysed suffix, at its new instruction offset. -/
theorem arm_suffix : region arm64Instructions 72 = region Crypto.BlsFpSqrt.arm64Instructions 68 := by
  decide +kernel

theorem x86_suffix : region x86Instructions 57 = region Crypto.BlsFpSqrt.x86Instructions 54 := by
  decide +kernel

theorem x86_adx_suffix : region x86ADXInstructions 57 = region Crypto.BlsFpSqrt.x86Instructions 54 := by
  decide +kernel

theorem riscv_suffix : region riscvInstructions 58 = region Crypto.BlsFpSqrt.riscvInstructions 56 := by
  decide +kernel

end Crypto.BlsFpSqrt.Standard
