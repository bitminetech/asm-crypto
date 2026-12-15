import Proofs.BlsSkToPk.ARMCapture
import Proofs.BlsG1Mul.ARMOne

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsSkToPk.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsG1Neg.ARM64 (pairCode copiedPairs copy_pairs copy_pairs_memory WordGrants copyRegion)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem gate_bytes : gate = [.cbz .W64 true .x0 132#64] := by decide +kernel

theorem generator_setup_bytes : generatorSetup =
    [.adr false .x9 32072#64, addImm .x11 .x9 0, addImm .x12 .sp 32] := by decide +kernel

theorem one_setup_bytes : oneSetup = Crypto.BlsG1Mul.ARM64.oneSetup 31524#64 128 := by decide +kernel

theorem copy_bytes : generatorCopy = pairCode 6 ∧ oneCopy = pairCode 3 := by decide +kernel

end Crypto.BlsSkToPk.ARM64
