import Proofs.BlsSkToPk.RISCVCapture
import Proofs.BlsG1Mul.RISCVStandardCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy)

theorem gate_bytes : gate = [scalar (.branch .ne 10 0 92) 2] := by decide +kernel

theorem generator_setup_bytes : generatorSetup =
    [scalar (.auipc 5 24576) 4, scalar (.addi 5 5 1030) 4, scalar (.add 29 0 5) 2,
     scalar (.addi 30 2 32) 4, scalar (.addi 7 0 12) 2] := by decide +kernel

theorem one_setup_bytes : oneSetup =
    [scalar (.auipc 29 24576) 4, scalar (.addi 29 29 508) 4, scalar (.addi 29 29 56) 4,
     scalar (.addi 30 2 128) 4, scalar (.addi 7 0 6) 2] := by decide +kernel

theorem copy_bytes : generatorCopy = roundCopy ∧ oneCopy = roundCopy := by decide +kernel

end Crypto.BlsSkToPk.RISCV64
