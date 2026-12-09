import Models.BlsFpMulImage
import Models.BlsFpMulStandardImage

namespace Crypto.BlsFpMul.ARM64

/-- The staged entry has the original frame, then four argument moves. -/
theorem staged_frame_bytes :
    Standard.arm64Instructions.take 3 = arm64Instructions.take 3 := by decide +kernel

/-- After the argument moves, the operand loads are unchanged. -/
theorem staged_load_bytes :
    (Standard.arm64Instructions.drop 7).take 3 = (arm64Instructions.drop 3).take 3 := by
  decide +kernel

/-- Apart from the PC-relative table address and status instruction, the body is unchanged. -/
theorem staged_body_bytes :
    ((Standard.arm64Instructions.drop 11).take (arm64Instructions.length - 11)) =
      ((arm64Instructions.drop 7).take (arm64Instructions.length - 11)) := by
  decide +kernel

theorem staged_return_bytes :
    Standard.arm64Instructions.drop (Standard.arm64Instructions.length - 4) =
      arm64Instructions.drop (arm64Instructions.length - 4) := by decide +kernel

end Crypto.BlsFpMul.ARM64
