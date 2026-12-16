import Proofs.KzgFft.RISCVComposite
import Proofs.BlsG2Mul.RISCVStandardSailRetire
import Proofs.KzgRootsOfUnity.Qualified.RISCVSail

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op valid projection)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def admissible : Piece → Op → Bool
  | .add | .sub => fun
    | .core inner => Crypto.BlsG2Mul.Standard.RISCV64.combinedValid inner
    | .shiftLeft .. => false
  | _ => valid

def project : Piece → Nat × LeanRV64D.instruction → Option Op
  | .add | .sub => fun i => (Crypto.X25519.Invert.RISCV64.callerInstruction i).map Op.core
  | _ => projection

theorem child_valid (s : CPU) (r : Piece) :
    ((images s.pc).bytes r).all
      (fun chunk => ((images s.pc).decoder r chunk).any (admissible r)) = true := by
  cases r <;> dsimp only [images,admissible] <;> decide +kernel

end Crypto.Kzg.Fft.RISCV64
