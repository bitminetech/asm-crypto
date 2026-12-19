import Proofs.P256PointLoad.Decode
import Proofs.Poly1305.Layout

namespace Crypto.P256.PointLoad

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

namespace X86_64

open X86

private def calls : List (Nat × Int) :=
  [(0xe6, 0x1090), (0xfb, 0x1090), (0x12e, 0x1090), (0x142, 0x1090),
   (0x155, 0x1460), (0x16a, 0x1460), (0x180, 0x14d0), (0x198, 0x1460), (0x1ad, 0x1090)]

private def bytes := PointLoadImage.X86_64.instructions

def atOffset (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes) offset

theorem calls_link : linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow 0 bytes calls 0x1ff = true := by
  decide +kernel

def moveArgument (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def addressArgument (dst src : GPR) (offset : BitVec 64) (width : Nat) : Instr :=
  ⟨.lea .q dst {base := some src, disp := offset}, width⟩

def callArguments : Fin 9 → List Instr
  | 0 => [addressArgument .rdi .rsp 0 4, addressArgument .rsi .r15 72 4, moveArgument .rdx .r15, moveArgument .rcx .rbx]
  | 1 => [addressArgument .rdi .rsp 32 5, addressArgument .rsi .r15 72 4, moveArgument .rdx .r15, addressArgument .rcx .rbx 32 4]
  | 2 => [moveArgument .rdi .rbx, moveArgument .rsi .rbx, moveArgument .rdx .r15, addressArgument .rcx .rsp 64 5]
  | 3 => [addressArgument .rdi .rsp 64 5, moveArgument .rsi .rbx, moveArgument .rdx .r15, addressArgument .rcx .rsp 0 4]
  | 4 => [moveArgument .rdi .rbx, moveArgument .rsi .rbx, moveArgument .rdx .r15, addressArgument .rcx .rsp 96 5]
  | 5 => [addressArgument .rdi .rsp 96 5, moveArgument .rsi .rbx, moveArgument .rdx .r15, addressArgument .rcx .rsp 32 5]
  | 6 => [addressArgument .rdi .rsp 0 4, addressArgument .rsi .rsp 32 5, moveArgument .rdx .r15, addressArgument .rcx .rsp 64 5]
  | 7 => [addressArgument .rdi .rsp 64 5, ⟨.lea .q .rsi {ripRel := true, disp := 0x14b7}, 7⟩, moveArgument .rdx .r15, addressArgument .rcx .rsp 0 4]
  | 8 => [addressArgument .rdi .rbx 32 4, addressArgument .rsi .rbx 32 4, moveArgument .rdx .r15, addressArgument .rcx .rsp 96 5]

def argumentOffset (i : Fin 9) : Nat := #[0xd8, 0xeb, 0x120, 0x133, 0x147, 0x15a, 0x16f, 0x185, 0x19d][i]

private def checkArguments (offset : Nat) : List Instr → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.len) tail

theorem arguments_link : ∀ i : Fin 9, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk scalar)

private def calls : List (Nat × Int) :=
  [(0x332, 0xca0), (0x342, 0xca0), (0x36e, 0xca0), (0x37a, 0xca0),
   (0x386, 0x1130), (0x392, 0x1130), (0x39e, 0x1220), (0x3b0, 0x1130), (0x3c0, 0xca0)]

private def bytes := PointLoadImage.RISCV64.instructions

def atOffset (offset : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength bytes) 0 bytes) offset

theorem calls_link : linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow 0 bytes calls 0x410 = true := by
  decide +kernel

def moveArgument (dst src : Reg) : Op := scalar (.add dst 0 src) 2
def addressArgument (dst src : Reg) (offset : BitVec 64) (width : Nat) : Op := scalar (.addi dst src offset) width

def callArguments : Fin 9 → List Op
  | 0 => [moveArgument 10 2, addressArgument 11 27 72 4, moveArgument 12 27, moveArgument 13 9]
  | 1 => [addressArgument 10 2 32 2, addressArgument 11 27 72 4, moveArgument 12 27, addressArgument 13 9 32 4]
  | 2 => [moveArgument 10 9, moveArgument 11 9, moveArgument 12 27, addressArgument 13 2 64 2]
  | 3 => [addressArgument 10 2 64 2, moveArgument 11 9, moveArgument 12 27, moveArgument 13 2]
  | 4 => [moveArgument 10 9, moveArgument 11 9, moveArgument 12 27, addressArgument 13 2 96 2]
  | 5 => [addressArgument 10 2 96 2, moveArgument 11 9, moveArgument 12 27, addressArgument 13 2 32 2]
  | 6 => [moveArgument 10 2, addressArgument 11 2 32 2, moveArgument 12 27, addressArgument 13 2 64 2]
  | 7 => [addressArgument 10 2 64 2, scalar (.auipc 11 4096) 4, addressArgument 11 11 84 4, moveArgument 12 27, moveArgument 13 2]
  | 8 => [addressArgument 10 9 32 4, addressArgument 11 9 32 4, moveArgument 12 27, addressArgument 13 2 96 2]

def argumentOffset (i : Fin 9) : Nat := #[0x328, 0x336, 0x366, 0x372, 0x37e, 0x38a, 0x396, 0x3a2, 0x3b4][i]

private def checkArguments (offset : Nat) : List Op → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.width) tail

theorem arguments_link : ∀ i : Fin 9, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end RISCV64
end Crypto.P256.PointLoad
