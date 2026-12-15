import Proofs.BlsSkToPk.RISCVCompress
import Proofs.BlsSkToPk.RISCVSecret
import Proofs.BlsG1Mul.RISCVStandardAmbient

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def secretBase (base : Addr) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.riscvSecretDelta
def mulBase (base : Addr) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.riscvMultiplyDelta
def compressBase (base : Addr) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.riscvCompressDelta

inductive Part where
  | main
  | secret
  | multiply (i : BlsG1Mul.Standard.RISCV64.Image)

def mulAnchor (entry : CPU) := {entry with pc := mulBase entry.pc}

def imagesAt (entry : CPU) : Images Part where
  bytes
    | .main => Crypto.BlsSkToPk.Image.riscvInstructions
    | .secret => Crypto.BlsSecretKey.RISCV64.instructions
    | .multiply i => (BlsG1Mul.Standard.RISCV64.imagesAt (mulAnchor entry)).bytes i
  address
    | .main => entry.pc
    | .secret => secretBase entry.pc
    | .multiply i => (BlsG1Mul.Standard.RISCV64.imagesAt (mulAnchor entry)).address i
  decoder
    | .main | .secret => decodeChunk
    | .multiply i => (BlsG1Mul.Standard.RISCV64.imagesAt (mulAnchor entry)).decoder i

theorem embed_multiply {entry u s t : CPU} {events} (pc : u.pc = mulBase entry.pc)
    (run : Replay (BlsG1Mul.Standard.RISCV64.imagesAt u) s events t) :
    Replay (imagesAt entry) s events t := by
  rw [BlsG1Mul.Standard.RISCV64.images_public u (mulAnchor entry) pc] at run
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt entry) (r := .multiply image) fetched grants ih

end Crypto.BlsSkToPk.RISCV64
