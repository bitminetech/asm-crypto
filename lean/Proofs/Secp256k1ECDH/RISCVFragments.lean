import Proofs.Secp256k1ECDH.RISCVEntry
import Proofs.Secp256k1ECDH.RISCVSerialize

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode)

set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

theorem entry_checked (base : Addr) : checkFragment (imagesAt base) .main 0 entryCode = true := by
  change checkFragment (imagesAt 0) .main 0 entryCode = true
  decide +kernel

theorem peer_checked (base : Addr) : checkFragment (imagesAt base) .main 42 peerGate = true := by
  change checkFragment (imagesAt 0) .main 42 peerGate = true
  decide +kernel

theorem key_checked (base : Addr) : checkFragment (imagesAt base) .main 46 loadScalar = true := by
  change checkFragment (imagesAt 0) .main 46 loadScalar = true
  decide +kernel

theorem validation_checked (base : Addr) : checkFragment (imagesAt base) .main 342 gate = true := by
  change checkFragment (imagesAt 0) .main 342 gate = true
  decide +kernel

theorem inputs_checked (base : Addr) : checkFragment (imagesAt base) .main 442 setupMul = true := by
  change checkFragment (imagesAt 0) .main 442 setupMul = true
  decide +kernel

theorem child_edges_checked (base : Addr) :
    checkFragment (imagesAt base) .main 450 (mulArguments ++ [callMul]) = true ∧
    checkFragment (imagesAt base) .main 460 (affineArguments ++ [callAffine]) = true := by
  change checkFragment (imagesAt 0) .main 450 (mulArguments ++ [callMul]) = true ∧
    checkFragment (imagesAt 0) .main 460 (affineArguments ++ [callAffine]) = true
  decide +kernel

theorem output_checked (base : Addr) : checkFragment (imagesAt base) .main 468 successCode = true := by
  change checkFragment (imagesAt 0) .main 468 successCode = true
  decide +kernel

theorem return_checked (base : Addr) : checkFragment (imagesAt base) .main 748 restoreCode = true := by
  change checkFragment (imagesAt 0) .main 748 restoreCode = true
  decide +kernel

end Crypto.Secp256k1.ECDH.RISCV64
