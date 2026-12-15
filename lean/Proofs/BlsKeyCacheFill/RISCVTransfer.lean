import Proofs.BlsKeyCacheFill.RISCVCopyReplay
import Proofs.BlsKeyCacheFill.RISCVCompareAll
import Proofs.BlsFp12Conjugate.CopyMemory
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy)
theorem copy_bytes :
    keyStart = [scalar (.add 27 0 10) 2,scalar (.add 29 0 25) 2,
      scalar (.addi 30 26 8) 4,scalar (.addi 7 0 6) 2] ∧
    keyWord = roundCopy ∧
    pointStart = [scalar (.add 29 0 2) 2,scalar (.addi 30 26 56) 4,scalar (.addi 7 0 12) 2] ∧
    pointWord = roundCopy := by decide +kernel

end Crypto.BlsKeyCacheFill.RISCV64
