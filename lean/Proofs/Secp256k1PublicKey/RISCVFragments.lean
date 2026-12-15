import Proofs.Secp256k1PublicKey.RISCVSerialize

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode)

set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

theorem entry_checked (base : Addr) : checkFragment (imagesAt base) .main 0 entryCode = true := by
  change checkFragment (imagesAt 0) .main 0 entryCode = true
  decide +kernel

theorem validation_checked (base : Addr) : checkFragment (imagesAt base) .main 328 gate = true := by
  change checkFragment (imagesAt 0) .main 328 gate = true
  decide +kernel

theorem inputs_checked (base : Addr) : checkFragment (imagesAt base) .main 428 setupMul = true := by
  change checkFragment (imagesAt 0) .main 428 setupMul = true
  decide +kernel

theorem child_edges_checked (base : Addr) :
    checkFragment (imagesAt base) .main 524 (mulArguments ++ [callMul]) = true ∧
    checkFragment (imagesAt base) .main 534 (affineArguments ++ [callAffine]) = true := by
  change checkFragment (imagesAt 0) .main 524 (mulArguments ++ [callMul]) = true ∧
    checkFragment (imagesAt 0) .main 534 (affineArguments ++ [callAffine]) = true
  decide +kernel

theorem output_checked (base : Addr) : checkFragment (imagesAt base) .main 542 successCode = true := by
  change checkFragment (imagesAt 0) .main 542 successCode = true
  decide +kernel

theorem return_checked (base : Addr) : checkFragment (imagesAt base) .main 822 restoreCode = true := by
  change checkFragment (imagesAt 0) .main 822 restoreCode = true
  decide +kernel

end Crypto.Secp256k1.PublicKey.RISCV64
