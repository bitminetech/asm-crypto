import Proofs.BlsG1Neg.RISCV64Code
import Proofs.BlsFpNeg.RISCV64StandardActual
namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsG1Neg.RISCV64 (copyWord copyCoordinate)

def image : List (Array UInt8) := [
  #[0x59, 0x71],
  #[0x06, 0xf8],
  #[0x26, 0xfc],
  #[0xca, 0xe0],
  #[0xaa, 0x84],
  #[0x2e, 0x89],
  #[0xa6, 0x8e],
  #[0x4a, 0x8f],
  #[0x99, 0x43],
  #[0x03, 0xbe, 0x0e, 0x00],
  #[0x23, 0x30, 0xcf, 0x01],
  #[0xa1, 0x0e],
  #[0x21, 0x0f],
  #[0xfd, 0x13],
  #[0xe3, 0x99, 0x03, 0xfe],
  #[0x93, 0x8e, 0x04, 0x06],
  #[0x13, 0x0f, 0x09, 0x06],
  #[0x99, 0x43],
  #[0x03, 0xbe, 0x0e, 0x00],
  #[0x23, 0x30, 0xcf, 0x01],
  #[0xa1, 0x0e],
  #[0x21, 0x0f],
  #[0xfd, 0x13],
  #[0xe3, 0x99, 0x03, 0xfe],
  #[0x93, 0x8e, 0x04, 0x03],
  #[0x0a, 0x8f],
  #[0x99, 0x43],
  #[0x03, 0xbe, 0x0e, 0x00],
  #[0x23, 0x30, 0xcf, 0x01],
  #[0xa1, 0x0e],
  #[0x21, 0x0f],
  #[0xfd, 0x13],
  #[0xe3, 0x99, 0x03, 0xfe],
  #[0x0a, 0x85],
  #[0x93, 0x05, 0x09, 0x03],
  #[0xef, 0xa0, 0x10, 0x5d],
  #[0x01, 0x45],
  #[0xc2, 0x70],
  #[0xe2, 0x74],
  #[0x06, 0x69],
  #[0x65, 0x61],
  #[0x82, 0x80]
]
def frameSaved : List Crypto.RISCV64.Reg := [1, 9, 18]

def prologue : List Op := scalar (.addi 2 2 (-112#64)) 2 ::
    (frameSaved.zipIdx).map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (48 + 8 * i))) 2)
def epilogue : List Op :=
  (frameSaved.zipIdx).map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (48 + 8 * i))) 2) ++
    [scalar (.addi 2 2 112) 2, scalar .ret 2]
def entry : List Op := prologue ++ [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]
def copyX : List Op := copyCoordinate [scalar (.add 29 0 9) 2, scalar (.add 30 0 18) 2]
def copyZ : List Op := copyCoordinate [scalar (.addi 29 9 96) 4, scalar (.addi 30 18 96) 4]
def stage : List Op := copyCoordinate [scalar (.addi 29 9 48) 4, scalar (.add 30 0 2) 2]
def arguments : List Op := [scalar (.add 10 0 2) 2, scalar (.addi 11 18 48) 4]
def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (44592 - 96))))
def beforeCall : List Op := entry ++ copyX ++ copyZ ++ stage ++ arguments
def afterCall : List Op := scalar (.addi 10 0 0) 2 :: epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall
set_option maxRecDepth 8192 in
theorem exact_program : image.mapM decodeChunk = some program := by decide +kernel
theorem call_offset : (beforeCall.map Op.width).sum = 96 := by decide +kernel
#print axioms exact_program
end Crypto.BlsG1Neg.RISCV64Actual
