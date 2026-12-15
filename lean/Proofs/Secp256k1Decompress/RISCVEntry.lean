import Proofs.Secp256k1Decompress.RISCVInvocation
import Proofs.Poly1305.RISCV64Fragments
import Proofs.X25519Add.RISCV64Frames
import Proofs.KzgFrFromDigest.RISCVCode

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Kzg.FrFromDigest.RISCV64 (saved)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def enter : List Op :=
  scalar (.addi 2 2 (-272#64)) 2 ::
    saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (160 + 8 * i))) 2)

def setup : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 11 0 2) 2, scalar (.add 10 0 9) 2]

def leave : List Op :=
  saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (160 + 8 * i))) 2) ++
    [scalar (.addi 2 2 272) 2, scalar .ret 2]

def opened (s : CPU) := execute enter s

private def decodedSlice (i count : Nat) :=
  ((DecompressImage.RISCV64.instructions.drop i).take count).mapM Crypto.Poly1305.RISCV64.decodeChunk

theorem entry_images :
    decodedSlice 0 14 = some enter ∧ decodedSlice 14 4 = some setup ∧
    decodedSlice (DecompressImage.RISCV64.instructions.length - 15) 15 = some leave := by
  decide +kernel

end Crypto.Secp256k1.Decompress.RISCV64
