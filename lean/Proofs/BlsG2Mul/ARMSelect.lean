import Proofs.BlsG1Mul.ARMSelect
import Proofs.BlsG2Mul.ARMCode
import Proofs.BlsG1Mul.ARMInspect

namespace Crypto.BlsG2Mul.ARM64

export Crypto.BlsG1Mul.ARM64 (selectWord dst src selectWord_effect selectWord_frame examineBit scalarAddr inspect_effect)
open Crypto.BlsG2MulProfileImage
open Crypto.Keccak256.ARM64 (decodeChunk)

theorem selectWord_code :
    ((arm64Instructions.drop 85).take 5).mapM decodeChunk = some selectWord := by
  decide +kernel

theorem inspect_code :
    ((arm64Instructions.drop 79).take 3).mapM decodeChunk = some examineBit := by
  decide +kernel

end Crypto.BlsG2Mul.ARM64
