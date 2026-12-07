import Proofs.SHA512Blocks.RISCV64BoundaryDecode
import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute decodeChunk)
open Crypto.SHA512Block.RISCV64 (oneBlockHeader wideEnter wideLeave)

def nativeEnter := wideEnter 640 ++ [countLoad]
def nativeGate := countLoad :: oneBlockHeader.take 1
def nativeReturn := statusWrite :: wideLeave 640

theorem nativeEnter_bound :
    (Image.RISCV64.take 15).mapM decodeChunk = some nativeEnter := by decide +kernel

theorem nativeGate_bound :
    ((Image.RISCV64.drop 14).take 2).mapM decodeChunk = some nativeGate := by decide +kernel

theorem nativeReturn_bound :
    (Image.RISCV64.drop 420).mapM decodeChunk = some nativeReturn := by decide +kernel

theorem nativeGate_serial (s : CPU) :
    execute nativeGate s = execute (oneBlockHeader.take 1) (execute [countLoad] s) := by
  simp only [nativeGate, execute, List.foldl_cons, List.foldl_nil]

theorem nativeReturn_serial (s : CPU) :
    execute nativeReturn s = execute (wideLeave 640) (execute [statusWrite] s) := by
  simp only [nativeReturn, execute, List.foldl_cons, List.foldl_nil]

end Crypto.SHA512Blocks.RISCV64
