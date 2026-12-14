import Models.Secp256k1ModPowImage
import Proofs.P256ModMul.RISCVCode
import Proofs.X25519Invert.RISCV64Program

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.X25519.Invert.RISCV64 (Op scalar flow)
open Crypto.AES128CTR.RISCV64 (aesCall)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes == #[0xb3, 0xd2, 0x42, 0x01] then some (.shiftRight 5 5 20)
  else Crypto.X25519.Invert.RISCV64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

def load (dst src : Reg) (off : Addr) (width : Nat) : Op := scalar (.load .double dst src off) width

def store (src dst : Reg) (off : Addr) (width : Nat) : Op := scalar (.store .double src dst off) width

def move (dst src : Reg) : Op := scalar (.add dst 0 src) 2

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def saves : List Op := saved.zipIdx.map fun (r, i) => store r 2 (BitVec.ofNat 64 (96 + 8 * i)) 2

def restores : List Op := saved.zipIdx.map fun (r, i) => load r 2 (BitVec.ofNat 64 (96 + 8 * i)) 2

def copyWords (dst src : Reg) (outOff inOff : Addr) (loadSize storeSize : Nat) : List Op :=
  [0#64, 8, 16, 24].flatMap fun off => [load 5 src (inOff + off) loadSize, store 5 dst (outOff + off) storeSize]

def enter : List Op := [scalar (.addi 2 2 (-208#64)) 2] ++ saves ++ [move 9 13, move 18 11, move 19 12] ++
  copyWords 2 10 0 0 4 2 ++ copyWords 2 19 32 40 4 2 ++ [scalar (.addi 20 0 255) 4]

def prepare (square : Bool) : List Op :=
  [scalar (.addi 10 2 (if square then 32 else 64)) 2,
   if square then scalar (.addi 11 2 32) 2 else move 11 2, move 12 19,
   scalar (.addi 13 2 (if square then 64 else 32)) 2]

def square : Op := .core (aesCall (BitVec.ofNat 64 (multiplierOffset - 94)))

def multiply : Op := .core (aesCall (BitVec.ofNat 64 (multiplierOffset - 146)))

def examineBit : List Op := [scalar (.srli 5 20 6) 4, scalar (.slli 5 5 3) 2,
  scalar (.add 5 5 18) 2, load 5 5 0 4, .shiftRight 5 5 20, scalar (.andi 5 5 1) 4]

def skip : Op := scalar (.branch .eq 5 0 16) 4

def latch : List Op := [scalar (.addi 20 20 (-1#64)) 2, .core (.branchNonnegative 20 (-66#64))]

def leave : List Op := copyWords 9 2 0 32 2 4 ++ [scalar (.addi 10 0 0) 2] ++ restores ++ [scalar (.addi 2 2 208) 2, scalar .ret 2]

def saveSquare := copyWords 2 2 32 64 2 2

def code : List Op := enter ++ prepare true ++ [square] ++ saveSquare ++ examineBit ++ [skip] ++ prepare false ++ [multiply] ++ latch ++ leave

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem layout : instructions.mapM decodeChunk = some code ∧
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow
      0 instructions [(94, multiplierOffset), (146, multiplierOffset)] 210 = true := by
  decide +kernel

end Crypto.Secp256k1.ModPow.RISCV64
