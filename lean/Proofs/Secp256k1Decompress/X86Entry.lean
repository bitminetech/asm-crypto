import Proofs.Secp256k1Decompress.X86Invocation
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveCode returnCode)

set_option maxRecDepth 14000
set_option maxHeartbeats 6200000

def enter : List Instr := Crypto.Poly1305.X86_64.callerEnter 168#64 7

def setup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩]

def leave : List Instr := returnCode 168#64 7

def opened (s : Cpu) := execute enter s

private def decodedSlice (i count : Nat) :=
  ((DecompressImage.X86_64.instructions.drop i).take count).mapM decodeChunk

theorem entry_images :
    decodedSlice 0 7 = some enter ∧ decodedSlice 7 4 = some setup ∧
    decodedSlice (DecompressImage.X86_64.instructions.length - 8) 8 = some leave := by
  decide +kernel

end Crypto.Secp256k1.Decompress.X86_64
