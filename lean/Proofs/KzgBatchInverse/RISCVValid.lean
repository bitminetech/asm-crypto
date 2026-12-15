import Proofs.KzgBatchInverse.RISCVPlatform
import Proofs.KzgFrPow.RISCVSailLinked
import Proofs.RISCV64.Generated.SailKzgFrInverseQualifiedDecode

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op valid)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem child_valid (s : CPU) (r : Piece) :
    ((images s.pc).bytes r).all
      (fun chunk => ((images s.pc).decoder r chunk).any valid) = true := by
  cases r with
  | main | inverse => dsimp only [images];decide +kernel
  | child k => cases k <;> dsimp only [images] <;> decide +kernel

end Crypto.Kzg.BatchInverse.RISCV64
