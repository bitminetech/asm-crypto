import Proofs.Secp256k1Decompress.ARMInvocation
import Proofs.P256PointLoad.ARMCoordinates
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.ChaCha20.KernelBV

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

def move (dest src : Reg) : Instr := .logicalShift .W64 .ORR dest .xzr src .LSL 0

def enter : List Instr := callerEnter 160

def setup : List Instr :=
  [move .x19 .x0, move .x20 .x1, .addSubImm .W64 .ADD .x1 .sp 0 false, move .x0 .x19]

def leave : List Instr := callerLeave 160

def opened (s : State) := runDecoded enter s

private def decodedSlice (i count : Nat) :=
  ((DecompressImage.ARM64.instructions.drop i).take count).mapM Crypto.Keccak256.ARM64.decodeChunk

theorem entry_images :
    decodedSlice 0 8 = some enter ∧ decodedSlice 8 4 = some setup ∧
    decodedSlice (DecompressImage.ARM64.instructions.length - 8) 8 = some leave := by
  decide +kernel

end Crypto.Secp256k1.Decompress.ARM64
