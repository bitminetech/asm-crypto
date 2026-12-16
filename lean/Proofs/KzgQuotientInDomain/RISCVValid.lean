import Proofs.KzgQuotientInDomain.RISCVPlatform
import Proofs.BlsG2Mul.RISCVStandardSailRetire
import Proofs.KzgBatchInverse.RISCVSailImages
import Proofs.RISCV64.Generated.SailKzgFrInverseQualifiedDecode

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op valid)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def admissible : Piece → Op → Bool
  | .add | .sub => Crypto.BlsG2Mul.Standard.RISCV64.combinedValid
  | _ => valid

def project : Piece → Nat × LeanRV64D.instruction → Option Op
  | .add | .sub => Crypto.X25519.Invert.RISCV64.callerInstruction
  | _ => Crypto.X25519.Invert.RISCV64.instruction

theorem child_valid (s : CPU) (r : Piece) :
    ((images s.pc).bytes r).all
      (fun chunk => ((images s.pc).decoder r chunk).any (admissible r)) = true := by
  cases r with
  | main | add | sub => dsimp only [images,admissible];decide +kernel
  | child k => exact BatchInverse.RISCV64.child_valid {s with pc := batch s.pc} k

end Crypto.Kzg.QuotientInDomain.RISCV64
